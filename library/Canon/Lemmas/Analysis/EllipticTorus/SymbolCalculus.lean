/-
Differential operators with smooth coefficients on an open set of coordinate space, with symbols.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.JetFunctional
import Canon.Lemmas.Analysis.DifferentialOperator.Leibniz
import Canon.Lemmas.Analysis.EllipticTorus.Symbol

/-!
# The calculus of symbols on an open set

An operator on maps `(ι → ℝ) → V` has symbol `σ` of order `m` on an open set `O` when it is there
a combination of the partial derivatives of degree at most `m` with smooth coefficients and `σ`
is the combination of the coefficients of degree `m` with the monomials.  Symbols add and
multiply under composition, and the operator determines its symbol.

## Main definitions

* `EllipticTorus.HasSymbol`: operators with their symbol.

## Main results

* `EllipticTorus.HasSymbol.comp`: composition.
* `EllipticTorus.HasSymbol.symbol_eq`: uniqueness of the symbol.
-/

open Set Filter DifferentialOperator
open scoped ContDiff Topology Nat

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Set (ι → ℝ)}
variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The operator has smooth coefficients of degree at most `m` on `O` and the symbol `σ`. -/
def HasSymbol (O : Set (ι → ℝ)) (m : ℕ) (σ : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] W)
    (A : ((ι → ℝ) → V) → (ι → ℝ) → W) : Prop :=
  ∃ a : (ι → ℕ) → (ι → ℝ) → V →L[ℂ] W, (∀ α, ContDiffOn ℝ ∞ (a α) O) ∧
    (∀ f, ContDiffOn ℝ ∞ f O →
      EqOn (A f) (fun x => ∑ α ∈ multiIndices ι m, a α x (multiPartial α f x)) O) ∧
    ∀ x ∈ O, ∀ ξ, σ x ξ = ∑ α ∈ (multiIndices ι m).filter (fun α => degree α = m),
      (realMonomial α ξ : ℂ) • a α x

omit [DecidableEq ι] in
/-- The monomials multiply. -/
theorem realMonomial_add (α β : ι → ℕ) (ξ : ι → ℝ) :
    realMonomial (α + β) ξ = realMonomial α ξ * realMonomial β ξ := by
  simp [realMonomial, pow_add, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
/-- Degrees add. -/
theorem degree_add (α β : ι → ℕ) : degree (α + β) = degree α + degree β :=
  Finset.sum_add_distrib

namespace HasSymbol

variable {m m' : ℕ} {σ σ' : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] W}
  {A A' : ((ι → ℝ) → V) → (ι → ℝ) → W}

/-- The operator and its symbol only count on the open set. -/
theorem congr (h : HasSymbol O m σ A) (hA : ∀ f, ContDiffOn ℝ ∞ f O → EqOn (A' f) (A f) O)
    (hσ : ∀ x ∈ O, ∀ ξ, σ' x ξ = σ x ξ) : HasSymbol O m σ' A' := by
  obtain ⟨a, ha, hf, hs⟩ := h
  exact ⟨a, ha, fun f hfd => (hA f hfd).trans (hf f hfd), fun x hx ξ =>
    (hσ x hx ξ).trans (hs x hx ξ)⟩

/-- Smooth maps go to smooth maps. -/
theorem contDiffOn (h : HasSymbol O m σ A) (hO : IsOpen O) {f : (ι → ℝ) → V}
    (hf : ContDiffOn ℝ ∞ f O) : ContDiffOn ℝ ∞ (A f) O := by
  obtain ⟨a, ha, hform, -⟩ := h
  exact (ContDiffOn.sum fun α _ =>
    contDiffOn_clm_apply_real (ha α) (contDiffOn_multiPartial hO hf α)).congr (hform f hf)

/-- The value at a point depends on the map near the point. -/
theorem apply_congr (h : HasSymbol O m σ A) {f g : (ι → ℝ) → V} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) {x : ι → ℝ} (hx : x ∈ O) (he : f =ᶠ[𝓝 x] g) : A f x = A g x := by
  obtain ⟨a, -, hform, -⟩ := h
  rw [hform f hf hx, hform g hg hx]
  exact Finset.sum_congr rfl fun α _ => by rw [multiPartial_eq_of_eventuallyEq α he]

/-- Maps equal on the set have equal images on it. -/
theorem eqOn (h : HasSymbol O m σ A) (hO : IsOpen O) {f g : (ι → ℝ) → V}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (he : EqOn f g O) :
    EqOn (A f) (A g) O :=
  fun _ hx => h.apply_congr hf hg hx (eventuallyEq_of_mem (hO.mem_nhds hx) he)

/-- The operator is additive. -/
theorem map_add (h : HasSymbol O m σ A) (hO : IsOpen O) {f g : (ι → ℝ) → V}
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) :
    EqOn (A fun x => f x + g x) (fun x => A f x + A g x) O := by
  obtain ⟨a, -, hform, -⟩ := h
  intro x hx
  simp only [hform _ (hf.add hg) hx, hform f hf hx, hform g hg hx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by
    rw [multiPartial_fun_add hO α hf hg hx, _root_.map_add]

/-- The operator commutes with constant scalars. -/
theorem map_smul (h : HasSymbol O m σ A) (hO : IsOpen O) (c : ℂ) {f : (ι → ℝ) → V}
    (hf : ContDiffOn ℝ ∞ f O) : EqOn (A fun x => c • f x) (fun x => c • A f x) O := by
  obtain ⟨a, -, hform, -⟩ := h
  intro x hx
  simp only [hform _ (hf.const_smul c) hx, hform f hf hx, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ => by
    rw [multiPartial_const_smul hO α c hf hx, ContinuousLinearMap.map_smul]

/-- The operator vanishes on the zero map. -/
theorem map_zero (h : HasSymbol O m σ A) (hO : IsOpen O) : EqOn (A 0) 0 O := by
  intro x hx
  have := h.map_smul hO 0 (f := 0) contDiffOn_const hx
  simp only [zero_smul] at this
  exact this

/-- A sum of operators of one order. -/
theorem add (h : HasSymbol O m σ A) (h' : HasSymbol O m σ' A') :
    HasSymbol O m (fun x ξ => σ x ξ + σ' x ξ) fun f x => A f x + A' f x := by
  obtain ⟨a, ha, hf, hs⟩ := h
  obtain ⟨b, hb, hg, ht⟩ := h'
  refine ⟨fun α x => a α x + b α x, fun α => (ha α).add (hb α), fun f hfd x hx => ?_,
    fun x hx ξ => ?_⟩
  · simp only [hf f hfd hx, hg f hfd hx, ← Finset.sum_add_distrib, add_apply]
  · simp only [hs x hx ξ, ht x hx ξ, ← Finset.sum_add_distrib, smul_add]

omit [NormedSpace ℂ W] in
/-- The zero operator. -/
theorem zero [NormedSpace ℂ W] :
    HasSymbol (ι := ι) (V := V) (W := W) O m (fun _ _ => 0) fun _ _ => 0 :=
  ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun _ _ _ _ => by simp, fun _ _ _ => by simp⟩

/-- A finite sum of operators of one order. -/
theorem finsetSum {β : Type*} (S : Finset β) {τ : β → (ι → ℝ) → (ι → ℝ) → V →L[ℂ] W}
    {B : β → ((ι → ℝ) → V) → (ι → ℝ) → W} (h : ∀ b ∈ S, HasSymbol O m (τ b) (B b)) :
    HasSymbol O m (fun x ξ => ∑ b ∈ S, τ b x ξ) fun f x => ∑ b ∈ S, B b f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (O := O) (m := m)
  | insert b S hb ih =>
    simp only [Finset.sum_insert hb]
    exact (h b (Finset.mem_insert_self b S)).add
      (ih fun c hc => h c (Finset.mem_insert_of_mem hc))

/-- A derivative with a coefficient. -/
theorem coeff_multiPartial {b : (ι → ℝ) → V →L[ℂ] W} (hb : ContDiffOn ℝ ∞ b O) {α : ι → ℕ}
    (hα : degree α = m) :
    HasSymbol O m (fun x ξ => (realMonomial α ξ : ℂ) • b x)
      fun f x => b x (multiPartial α f x) := by
  have hmem : α ∈ multiIndices ι m := mem_multiIndices.2 (le_of_eq hα)
  refine ⟨fun β => if β = α then b else fun _ => 0, fun β => ?_, fun f _ x _ => ?_,
    fun x _ ξ => ?_⟩
  · dsimp only
    split_ifs
    exacts [hb, contDiffOn_const]
  · simp only
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) fun h => absurd hmem h, if_pos rfl]
  · dsimp only
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ])
      fun h => absurd (Finset.mem_filter.2 ⟨hmem, hα⟩) h, if_pos rfl]

/-- The multiplication by a coefficient. -/
theorem coeff {b : (ι → ℝ) → V →L[ℂ] W} (hb : ContDiffOn ℝ ∞ b O) :
    HasSymbol O 0 (fun x _ => b x) fun f x => b x (f x) := by
  refine (coeff_multiPartial hb (α := 0) (by simp [degree])).congr (fun f _ x _ => ?_)
    fun x _ ξ => ?_
  · simp
  · simp [realMonomial]

/-- The composite has the product of the symbols. -/
theorem comp {τ : (ι → ℝ) → (ι → ℝ) → U →L[ℂ] V} {B : ((ι → ℝ) → U) → (ι → ℝ) → V}
    (h : HasSymbol O m σ A) (hO : IsOpen O) (h' : HasSymbol O m' τ B) :
    HasSymbol O (m + m') (fun x ξ => σ x ξ ∘L τ x ξ) fun f => A (B f) := by
  classical
  obtain ⟨a, ha, hf, hs⟩ := h
  obtain ⟨b, hb, hg, ht⟩ := id h'
  choose c hc hctop hexp using fun (α β : ι → ℕ) =>
    exists_multiPartial_clm_apply hO α (hb β)
  set S := (multiIndices ι m ×ˢ multiIndices ι m').sigma fun p => Finset.Iic p.1
  set e : (_p : (ι → ℕ) × (ι → ℕ)) × (ι → ℕ) → (ι → ℝ) → U →L[ℂ] W := fun t x =>
    (a t.1.1 x).comp (c t.1.1 t.1.2 t.2 x)
  have hdeg : ∀ t ∈ S, degree t.2 ≤ degree t.1.1 ∧ degree t.1.1 ≤ m ∧ degree t.1.2 ≤ m' := by
    intro t htS
    simp only [S, Finset.mem_sigma, Finset.mem_product, mem_multiIndices, Finset.mem_Iic] at htS
    exact ⟨Finset.sum_le_sum fun i _ => htS.2 i, htS.1.1, htS.1.2⟩
  have hmaps : ∀ t ∈ S, t.2 + t.1.2 ∈ multiIndices ι (m + m') := fun t htS => by
    obtain ⟨h1, h2, h3⟩ := hdeg t htS
    exact mem_multiIndices.2 ((degree_add t.2 t.1.2).trans_le (by omega))
  refine ⟨fun δ x => ∑ t ∈ S.filter (fun t => t.2 + t.1.2 = δ), e t x, fun δ => ?_,
    fun f hfd x hx => ?_, fun x hx ξ => ?_⟩
  · refine ContDiffOn.sum fun t _ => ?_
    exact ((ContinuousLinearMap.compL ℂ U V W).bilinearRestrictScalars ℝ).isBoundedBilinearMap
      |>.contDiff.comp₂_contDiffOn (ha _) (hc _ _ _)
  · have hBf : ContDiffOn ℝ ∞ (B f) O := h'.contDiffOn hO hfd
    have hterm : ∀ β, ContDiffOn ℝ ∞ (fun y => b β y (multiPartial β f y)) O := fun β =>
      contDiffOn_clm_apply_real (hb β) (contDiffOn_multiPartial hO hfd β)
    calc A (B f) x = ∑ p ∈ multiIndices ι m ×ˢ multiIndices ι m',
          ∑ γ ∈ Finset.Iic p.1, e ⟨p, γ⟩ x (multiPartial (γ + p.2) f x) := by
          rw [hf _ hBf hx, Finset.sum_product]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [multiPartial_eq_of_eventuallyEq α (eventuallyEq_of_mem (hO.mem_nhds hx) (hg f hfd)),
            multiPartial_fun_sum hO α _ (fun β _ => hterm β) hx]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hexp α β _ (contDiffOn_multiPartial hO hfd β) hx, map_sum]
          exact Finset.sum_congr rfl fun γ _ => by
            rw [← multiPartial_add hO γ β hfd hx]; rfl
      _ = ∑ t ∈ S, e t x (multiPartial (t.2 + t.1.2) f x) := by rw [Finset.sum_sigma]
      _ = _ := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [sum_apply]
          exact Finset.sum_congr rfl fun t htδ => by rw [(Finset.mem_filter.1 htδ).2]
  · have hzero : ∀ (α β γ : ι → ℕ), γ ≤ α → degree α ≤ m → degree β ≤ m' →
        ¬(degree α = m ∧ degree β = m' ∧ γ = α) → degree (γ + β) ≠ m + m' := by
      intro α β γ hγ hα hβ hne heq
      rw [degree_add] at heq
      have h1 : degree γ ≤ degree α := Finset.sum_le_sum fun i _ => hγ i
      refine hne ⟨by omega, by omega, funext fun i => le_antisymm (hγ i) ?_⟩
      by_contra hcon
      have : degree γ < degree α := Finset.sum_lt_sum (fun j _ => hγ j)
        ⟨i, Finset.mem_univ i, not_le.1 hcon⟩
      omega
    calc (σ x ξ).comp (τ x ξ)
        = ∑ p ∈ multiIndices ι m ×ˢ multiIndices ι m',
            if degree p.1 = m ∧ degree p.2 = m' then
              (realMonomial (p.1 + p.2) ξ : ℂ) • (a p.1 x).comp (b p.2 x) else 0 := by
          rw [hs x hx ξ, ht x hx ξ, Finset.sum_product, ContinuousLinearMap.finsetSum_comp,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hα : degree α = m
          · rw [if_pos hα, ContinuousLinearMap.comp_finsetSum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun β _ => ?_
            by_cases hβ : degree β = m'
            · rw [if_pos hβ, if_pos ⟨hα, hβ⟩, realMonomial_add, Complex.ofReal_mul,
                ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
            · simp [hβ]
          · simp [hα]
      _ = ∑ p ∈ multiIndices ι m ×ˢ multiIndices ι m', ∑ γ ∈ Finset.Iic p.1,
            if degree (γ + p.2) = m + m' then
              (realMonomial (γ + p.2) ξ : ℂ) • e ⟨p, γ⟩ x else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp only [Finset.mem_product, mem_multiIndices] at hp
          by_cases hp' : degree p.1 = m ∧ degree p.2 = m'
          · rw [if_pos hp', Finset.sum_eq_single p.1, if_pos (by rw [degree_add, hp'.1, hp'.2])]
            · simp only [e, hctop]
            · intro γ hγ hne
              rw [if_neg (hzero _ _ _ (Finset.mem_Iic.1 hγ) hp.1 hp.2 fun h => hne h.2.2)]
            · exact fun h => absurd (Finset.mem_Iic.2 le_rfl) h
          · rw [if_neg hp', Finset.sum_eq_zero]
            intro γ hγ
            rw [if_neg (hzero _ _ _ (Finset.mem_Iic.1 hγ) hp.1 hp.2 fun h => hp' ⟨h.1, h.2.1⟩)]
      _ = ∑ t ∈ S, if degree (t.2 + t.1.2) = m + m' then
            (realMonomial (t.2 + t.1.2) ξ : ℂ) • e t x else 0 := by rw [Finset.sum_sigma]
      _ = _ := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter]
          refine Finset.sum_congr rfl fun δ _ => ?_
          by_cases hδ : degree δ = m + m'
          · rw [if_pos hδ, Finset.smul_sum]
            exact Finset.sum_congr rfl fun t htδ => by
              rw [(Finset.mem_filter.1 htδ).2, if_pos hδ]
          · rw [if_neg hδ]
            exact Finset.sum_eq_zero fun t htδ => by
              rw [(Finset.mem_filter.1 htδ).2, if_neg hδ]

/-- The operator at the powers of a centred linear form gives the symbol. -/
theorem apply_linear_pow (h : HasSymbol O m σ A) {x : ι → ℝ} (hx : x ∈ O) (ξ : ι → ℝ) (v : V) :
    A (fun y => (∑ i, ξ i * (y i - x i)) ^ m • v) x = (m ! : ℂ) • σ x ξ v := by
  classical
  obtain ⟨a, -, hform, hs⟩ := h
  set ℓ : (ι → ℝ) →L[ℝ] ℝ := ∑ i, ξ i • ContinuousLinearMap.proj i
  have hℓ : ∀ i, ℓ (coordVector i) = ξ i := fun i => by
    simp [ℓ, coordVector, Pi.single_apply]
  have e : (fun y => (∑ i, ξ i * (y i - x i)) ^ m • v) = fun y => ℓ (y - x) ^ m • v := by
    funext y; simp [ℓ]
  have hsm : ContDiffOn ℝ ∞ (fun y => ℓ (y - x) ^ m • v) O :=
    (((ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).pow m).smul contDiff_const).contDiffOn
  rw [e, hform _ hsm hx, hs x hx ξ, sum_apply, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mem_multiIndices] at hα
  rw [multiPartial, partialList_linear_pow_smul, length_indexList, sub_self,
    ContinuousLinearMap.map_zero]
  split_ifs with hd
  · rw [hd, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, prod_map_indexList,
      ← Complex.coe_smul, ContinuousLinearMap.map_smul, smul_apply, smul_smul]
    simp [hℓ, realMonomial]
  · have : 0 < m - degree α := by unfold degree at *; omega
    rw [zero_pow this.ne', mul_zero, zero_smul, ContinuousLinearMap.map_zero]

/-- The operator determines the symbol. -/
theorem symbol_eq (h : HasSymbol O m σ A) (h' : HasSymbol O m σ' A')
    (he : ∀ f, ContDiffOn ℝ ∞ f O → EqOn (A f) (A' f) O) {x : ι → ℝ} (hx : x ∈ O) (ξ : ι → ℝ) :
    σ x ξ = σ' x ξ := by
  ext v
  have hsm : ContDiffOn ℝ ∞ (fun y : ι → ℝ => (∑ i, ξ i * (y i - x i)) ^ m • v) O :=
    (((ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)).pow
      m).smul contDiff_const).contDiffOn
  have h1 := he _ hsm hx
  rw [h.apply_linear_pow hx ξ v, h'.apply_linear_pow hx ξ v] at h1
  exact (smul_right_injective W (Nat.cast_ne_zero.2 m.factorial_ne_zero : (m ! : ℂ) ≠ 0)) h1

end HasSymbol

end EllipticTorus
