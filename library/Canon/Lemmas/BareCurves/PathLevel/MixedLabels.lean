/-
Perturbations given by labels, mixed with functions that do not depend on the point of the domain.
-/
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Labels.Family
import Canon.Lemmas.BareCurves.NaturalOperations
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Mixed labels

The labels of a perturbation depend on the point of the domain.  They are mixed with means, which
depend on the map only; the weights of the means are functions on the target.  Where the means have
replaced the labels, the perturbation does not depend on the point.

## Main results

* `BareCurves.isWithin_mixed`: mixtures are as small as the labels.
* `BareCurves.Family.IsGivenBy.exists_mixed`: the mixed perturbation.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {N N' A : ℕ}

section Coefficients

variable (e : Fin N' ≃ Option (Fin A) × Fin N) (w : Fin A → ℝ)

/-- The coefficients of templates at a point where their products with `A` functions have the values
`w`. -/
private def mixedCoefficient (c : Fin N' → ℝ) (j : Fin N) : ℝ :=
  ∑ o : Option (Fin A), o.elim 1 w * c (e.symm (o, j))

private theorem sum_mixedCoefficient_smul {F : Type*} [AddCommGroup F] [Module ℝ F] (c : Fin N' → ℝ)
    (B : Fin N → F) : ∑ l, c l • (e l).1.elim 1 w • B (e l).2 =
      ∑ j, mixedCoefficient e w c j • B j := by
  rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => .trans (Finset.sum_congr rfl fun o _ => ?_)
    Finset.sum_smul.symm
  rw [e.apply_symm_apply, mul_comm, mul_smul]

private theorem norm_mixedCoefficient_sub_le {w : Fin A → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a ≤ 1) (c c' : Fin N' → ℝ) :
    ‖mixedCoefficient e w c - mixedCoefficient e w c'‖ ≤ 2 * ‖c - c'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h0 (o : Option (Fin A)) : 0 ≤ o.elim 1 w := o.rec zero_le_one hw
  have h1 : ∑ o : Option (Fin A), o.elim 1 w = 1 + ∑ a, w a := Fintype.sum_option _
  simp only [mixedCoefficient, Pi.sub_apply, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun o _ => ?_).trans ((Finset.sum_mul ..
    ).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))))
  rw [norm_mul, Real.norm_of_nonneg (h0 o)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c - c') _) (h0 o)

end Coefficients

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X}

/-- **Mixtures** of a value `y p` and of means `b a` of all values are as small as these values. -/
theorem isWithin_mixed {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} (hσ : σ.IsTamed J) {x : X}
    {R : Fin N → EndoField E X} {P : Type*} {y : P → Fin N → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hy : ∀ p, IsWithin σ J δ x (∑ j, y p j • R j x) 0) {b : Fin A → Fin N → ℝ}
    (hb : ∀ a C, Convex ℝ C → IsClosed C → 0 ∈ C → (∀ p, y p ∈ C) → b a ∈ C) {w : Fin A → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : P) :
    IsWithin σ J δ x (∑ j, ((1 - s) * y p j + s * ∑ a, w a * b a j) • R j x) 0 := by
  refine (isWithin_iff_structureNorm hσ hδ).2 fun v => ?_
  let q : Seminorm ℝ (Fin N → ℝ) := (structureNorm hσ x).comp
    (Fintype.linearCombination ℝ fun j => structureAt (R j) x v)
  set ε := δ * structureNorm hσ x v
  have hε : 0 ≤ ε := by positivity
  have hq (c : Fin N → ℝ) : structureNorm hσ x ((∑ j, c j • R j x - 0) v) = q c := by
    rw [sub_zero]
    exact congrArg (structureNorm hσ x) ((sum_apply ..).trans
      (Fintype.linearCombination_apply ..).symm)
  have hC : Convex ℝ {c | q c ≤ ε} := by simpa using q.convexOn.convex_le ε
  have h1 (p) : q (y p) ≤ ε := (hq _).symm.trans_le ((isWithin_iff_structureNorm hσ hδ).1 (hy p) v)
  have h2 (a) : q (b a) ≤ ε := hb a _ hC (isClosed_le q.convexOn.locallyLipschitz.continuous
    continuous_const) (by simpa) h1
  have h3 : q (∑ a, w a • b a) ≤ ε := by
    refine (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _).trans
      ((Finset.sum_le_sum fun a _ => (?_ : _ ≤ w a * ε)).trans
        ((Finset.sum_mul ..).symm.trans_le (mul_le_of_le_one_left hε hw1)))
    rw [map_smul_eq_mul, Real.norm_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (h2 a) (hw a)
  rw [hq, show (fun j => (1 - s) * y p j + s * ∑ a, w a * b a j) =
    (1 - s) • y p + s • ∑ a, w a • b a by ext; simp]
  exact hC (h1 p) h3 (Icc.one_sub_mem hs).1 hs.1 (sub_add_cancel _ _)

section Labels

variable {T : Type} [TopologicalSpace T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X}

/-- Labels, multiplied by `1 - s`, together with the functions `b a`, multiplied by `s`. -/
private theorem Labels.exists_mixed {n : ℕ} (D : Labels σ J L n (Fin N → ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ t u k p, ‖D.label t u k p‖ ≤ B) {b : Fin A → T → BareMap L → Fin n → Fin N → ℝ}
    (hb : ∀ a, D.IsContinuous (b a)) (hbB : ∀ a t u k, ‖b a t u k‖ ≤ B) {s : T → BareMap L → ℝ}
    (hs : IsMapContinuous σ J L s) (hs' : ∀ t u, s t u ∈ Icc (0 : ℝ) 1)
    (e : Fin N' ≃ Option (Fin A) × Fin N) :
    ∃ D' : Labels σ J L n (Fin N' → ℝ), (∀ t u k p l, D'.label t u k p l =
      (e l).1.elim ((1 - s t u) * D.label t u k p (e l).2) fun a => s t u * b a t u k (e l).2) ∧
        ∀ t u k p, ‖D'.label t u k p‖ ≤ B := by
  refine ⟨⟨fun t u k p l => (e l).1.elim ((1 - s t u) * D.label t u k p (e l).2) fun a =>
    s t u * b a t u k (e l).2, fun t u k => contMDiff_pi_space.2 fun l => ?_,
      fun t u P O hO hP ε hε => ?_⟩, fun _ _ _ _ _ => rfl, fun t u k p =>
        (pi_norm_le_iff_of_nonneg hB).2 fun l => ?_⟩
  · rcases (e l).1 with _ | a
    · exact contMDiff_const.mul (contMDiff_pi_space.1 (D.contMDiff t u k) _)
    · exact contMDiff_const
  · have hf : D.IsContinuous fun t u k => (s t u, fun a => b a t u k) := fun t u k P =>
      ((hs t u P).comp (tendsto_fst.mono_left inf_le_left)).prodMk_nhds
        (tendsto_pi_nhds.2 fun a => hb a t u k P)
    have hε' : 0 < ε / (1 + B) := by positivity
    filter_upwards [hf.eventually_exists_perm t u P hO hP hε'] with q ⟨π, hπ⟩
    refine ⟨π, fun k p hp => (pi_norm_le_iff_of_nonneg hε.le).2 fun l => ?_⟩
    obtain ⟨h1, h2⟩ := hπ k
    replace h2 := (norm_le_pi_norm _ (e l).2).trans (h2 p hp)
    rw [Prod.dist_eq, max_lt_iff] at h1
    obtain ⟨h1, h3⟩ := h1
    rw [Real.dist_eq] at h1
    have h4 {x x' y y' : ℝ} (h : |y' - y| ≤ ε / (1 + B)) (hx : |x' - x| ≤ ε / (1 + B))
        (h0 : x ∈ Icc (0 : ℝ) 1) (hy : |y'| ≤ B) : |x' * y' - x * y| ≤ ε := by
      have h5 := mul_le_mul hx hy (abs_nonneg _) hε'.le
      have h6 := mul_le_mul h0.2 h (abs_nonneg _) zero_le_one
      rw [← abs_mul] at h5
      rw [← abs_of_nonneg h0.1, ← abs_mul, one_mul] at h6
      calc _ = |(x' - x) * y' + x * (y' - y)| := by ring_nf
        _ ≤ ε / (1 + B) * B + ε / (1 + B) := (abs_add_le _ _).trans (add_le_add h5 h6)
        _ = ε := by field_simp; ring
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases (e l).1 with _ | a
    · refine h4 h2 ?_ (Icc.one_sub_mem (hs' t u)) ((norm_le_pi_norm _ _).trans (hD _ _ _ _))
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact h1.le
    · exact h4 ((dist_le_pi_dist (b a _ _ _) _ _).trans ((dist_le_pi_dist _ _ a).trans h3.le))
        h1.le (hs' t u) ((norm_le_pi_norm _ _).trans (hbB _ _ _ _))
  · have h {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : |y| ≤ B) : |x * y| ≤ B := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans hy
    dsimp only
    rcases (e l).1 with _ | a
    · exact h (Icc.one_sub_mem (hs' t u)) ((norm_le_pi_norm _ _).trans (hD t u k p))
    · exact h (hs' t u) ((norm_le_pi_norm _ _).trans (hbB a t u k))

/-- The family that is `Γ₁` where `ρ` is positive, and `Γ` elsewhere. -/
private def Family.glue {Γ Γ₁ : Family σ J J₀ L} (h : Γ₁.number = Γ.number)
    {ρ : T → BareMap L → ℝ} (hρ : IsMapContinuous σ J L ρ) {r : ℝ} (hr : 0 < r)
    (hΓ : ∀ t u, 0 < ρ t u → ρ t u < r → ∀ k, Γ₁.branch t u k = Γ.branch t u (Fin.cast h k)) :
    Family σ J J₀ L where
  number := Γ₁.number
  number_pos := Γ₁.number_pos
  branch t u k := if 0 < ρ t u then Γ₁.branch t u k else Γ.branch t u (Fin.cast h k)
  comp_self t u k := by
    split_ifs
    exacts [Γ₁.comp_self t u k, Γ.comp_self t u _]
  contMDiff t u k := by
    split_ifs
    exacts [Γ₁.contMDiff t u k, Γ.contMDiff t u _]
  exists_support := by
    obtain ⟨K, hK, hKL, h₀⟩ := Γ.exists_support
    obtain ⟨K', hK', hKL', h₁⟩ := Γ₁.exists_support
    refine ⟨K ∪ K', hK.union hK', disjoint_union_left.2 ⟨hKL, hKL'⟩, fun t u k p x hx => ?_⟩
    split_ifs
    exacts [h₁ t u k p x fun hx' => hx (.inr hx'), h₀ t u _ p x fun hx' => hx (.inl hx')]
  continuity t u P O hO hP K hK ε hε := by
    by_cases h0 : 0 < ρ t u
    · filter_upwards [Γ₁.continuity t u P O hO hP K hK ε hε,
        (hρ t u P).eventually (lt_mem_nhds h0)] with q hq hq'
      simpa only [if_pos h0, if_pos hq']
    · filter_upwards [Γ.continuity t u P O hO hP K hK ε hε,
        (hρ t u P).eventually (gt_mem_nhds ((not_lt.1 h0).trans_lt hr))] with q ⟨π, hπ⟩ hq
      refine ⟨(finCongr h).symm.permCongr π, fun k p hp x hx => ?_⟩
      rw [if_neg h0, ite_eq_right_iff.2 fun hq' => hΓ _ _ hq' hq _]
      exact hπ (Fin.cast h k) p hp x hx

end Labels

variable [FiniteDimensional ℝ E]

/-- A smooth family of structures is close to one of them on compact sets, also if another structure
measures the distance. -/
private theorem eventually_isWithin {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {J' : ℝ → EndoField E X} {t₀ : ℝ}
    (hJ' : IsSmoothFamily J' t₀) {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, IsWithin σ J ε x (J' t x) (J' t₀ x) := by
  obtain ⟨O, hO, -, hJO⟩ := hJ'
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  have hO' : O ×ˢ univ ∈ 𝓝 (t₀, x) := prod_mem_nhds hO univ_mem
  let F (t : ℝ) : EndoField E X := fun x => J x + (J' t x - J' t₀ x)
  have hF : F t₀ = J := funext fun x => by simp [F]
  have h1 := contMDiffAt_of_conj (I := 𝓘(ℝ, ℝ)) (q := (t₀, x))
    (A := ![fun _ => J, J', fun _ => J' t₀]) (Φ := fun B => B 0 + (B 1 - B 2))
    (fun T B => by ext v; simp) (fun
      | 0 => (hJ.contMDiff x).comp (t₀, x) contMDiffAt_snd
      | 1 => hJO.contMDiffAt hO'
      | 2 => (hJO.contMDiffAt hO').comp (f := fun q : ℝ × X => (t₀, q.2)) (t₀, x)
          (contMDiffAt_const.prodMk contMDiffAt_snd)) (by fun_prop)
  filter_upwards [eventually_isWithin_of_continuousAt (J := F) h1.continuousAt (hF ▸ hσ) hε]
    with q hq v
  have h2 := hq v
  rw [hF, show F q.1 q.2 - J q.2 = J' q.1 q.2 - J' t₀ q.2 from add_sub_cancel_left _ _] at h2
  exact h2

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X}

/-- Combinations of templates are uniformly continuous functions of the coefficients, for all times
in the unit interval. -/
private theorem exists_forall_isWithin_sum (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J) {R : Fin N → EndoField E X}
    (hR : IsTemplate L R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c' : Fin N → ℝ, ‖c' - c‖ ≤ η → ∀ x,
      IsWithin (σ t) (J t) δ x (∑ j, c' j • R j x) (∑ j, c j • R j x) := by
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  have h : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c' : Fin N → ℝ, ‖c' - c‖ ≤ η → ∀ x,
      IsWithin (σ t) (J t) δ x (∑ j, c' j • R j x) (∑ j, c j • R j x) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    have hJ₀ := (hJ t₀).isAlmostComplexStructure
    obtain ⟨δ', hδ', -, h1⟩ := hσ'.exists_forall_le_two_mul hJ₀ (hσ t₀) hC one_pos
    obtain ⟨η, hη, h2⟩ := hR.exists_forall_isWithin_sum hJ₀ (hσ t₀) (half_pos hδ)
    filter_upwards [continuousAt_fst.eventually (Iic_mem_nhds hη), continuousAt_snd.eventually
      (h1.and ((hJ t₀).eventually_isWithin (hσ t₀) hC hδ'))] with z hz ht c c' hc x
    by_cases hx : x ∈ C
    · intro v
      have h3 (v) := ht.1 x hx (J z.2 x) (ht.2 x hx) v
      have h4 := h2 c c' (hc.trans hz) x v
      have h5 := mul_le_mul_of_nonneg_left (h3 v).1 (sq_nonneg δ)
      linarith [(h3 ((∑ j, c' j • R j x - ∑ j, c j • R j x) v)).2]
    · simp only [hRC _ x hx, smul_zero]
      exact isWithin_self (hσ _) _ _ _
  obtain ⟨η, h, hη⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨η, hη, h⟩

variable [T2Space X]

/-- **The mixed perturbation.**  The labels `D` of the family `Γ` are mixed with functions `b a`
that do not depend on the point, in the ratio `s`.  The weights of the functions `b a` are functions
`χ a` on the target. -/
theorem Family.IsGivenBy.exists_mixed (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J) (hJ₀ : ∀ t, IsSmoothFamily J₀ t)
    {Γ : Family σ J J₀ L} {O : Set X} {ρ : ℝ → BareMap L → ℝ} {N : ℕ} {R : Fin N → EndoField E X}
    {W : Fin N → Set X} {D : Labels σ J L Γ.number (Fin N → ℝ)} (hΓ : Γ.IsGivenBy O ρ R W D)
    (hρ : IsMapContinuous σ J L ρ) (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) (1 / 4) x (∑ j, D.label t u k p j • R j x) 0)
    {A : ℕ} {χ : Fin A → X → ℝ} (hχ : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ a))
    (hχ0 : ∀ a x, 0 ≤ χ a x) (hχ1 : ∀ x, ∑ a, χ a x ≤ 1)
    {b : Fin A → ℝ → BareMap L → Fin Γ.number → Fin N → ℝ} (hb : ∀ a, D.IsContinuous (b a))
    (hbD : ∀ a t u k C, Convex ℝ C → IsClosed C → 0 ∈ C → (∀ p, D.label t u k p ∈ C) →
      b a t u k ∈ C) {s : ℝ → BareMap L → ℝ} (hs : IsMapContinuous σ J L s)
    (hs' : ∀ t u, s t u ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hsρ : ∀ t u, ρ t u ≤ r → s t u = 0)
    (hst : ∀ t ∉ Icc (0 : ℝ) 1, ∀ u, s t u = 0) :
    ∃ (Γ' : Family σ J J₀ L) (h : Γ'.number = Γ.number) (N' : ℕ) (R' : Fin N' → EndoField E X)
      (W' : Fin N' → Set X) (D' : Labels σ J L Γ'.number (Fin N' → ℝ)), Γ'.IsGivenBy O ρ R' W' D' ∧
      (∀ t u, s t u = 0 → ∀ k, Γ'.branch t u k = Γ.branch t u (Fin.cast h k)) ∧
      (∀ t u, s t u = 1 → ∀ k p q, D'.label t u k p = D'.label t u k q) ∧
      (∀ t u k p x, ∑ j, D'.label t u k p j • structureAt (R' j) x =
        ∑ j, ((1 - s t u) * D.label t u (Fin.cast h k) p j +
          s t u * ∑ a, χ a x * b a t u (Fin.cast h k) j) • structureAt (R j) x) ∧
      ∀ t u, 0 < ρ t u → ∀ k p x, Γ'.branch t u k p x = conjugateStructure (E := E)
        (structureAt (J₀ t) x) (∑ j, ((1 - s t u) * D.label t u (Fin.cast h k) p j +
          s t u * ∑ a, χ a x * b a t u (Fin.cast h k) j) • structureAt (R j) x) := by
  obtain ⟨r₀, hr₀, h₀⟩ := hΓ.exists_isUnit
  have hB (t u k p) : ‖D.label t u k p‖ ≤ r₀⁻¹ := (h₀ t u k p _ (by simpa using hr₀.le)).1
  have hbB (a t u k) : ‖b a t u k‖ ≤ r₀⁻¹ := by
    simpa using hbD a t u k (Metric.closedBall 0 r₀⁻¹) (convex_closedBall _ _)
      Metric.isClosed_closedBall (by simpa using hr₀.le) fun p => by simpa using hB t u k p
  let e := (Fintype.equivFin (Option (Fin A) × Fin N)).symm
  obtain ⟨D', hD', hB'⟩ := D.exists_mixed (inv_nonneg.2 hr₀.le) hB hb hbB hs hs' e
  let R' (l : Fin _) : EndoField E X := fun x => (e l).1.elim 1 (χ · x) • R (e l).2 x
  have hR' : IsWindowed L O R' fun l => W (e l).2 := by
    obtain ⟨C, hC, hCL, hRC⟩ := hΓ.isWindowed.isTemplate.exists_support
    refine ⟨⟨fun l x => (hΓ.isWindowed.isTemplate.isSmoothEndoAt _ x).smul ?_, C, hC, hCL,
      fun l x hx => ?_⟩, fun l => hΓ.isWindowed.isOpen _, fun l => ?_⟩
    · rcases (e l).1 with _ | a
      · exact contMDiffAt_const
      · exact hχ a x
    · exact (congrArg _ (hRC _ x hx)).trans (smul_zero _)
    · obtain ⟨C, hC, hCW, hRC⟩ := hΓ.isWindowed.exists_support (e l).2
      exact ⟨C, hC, hCW, fun x hx => (congrArg _ (hRC x hx)).trans (smul_zero _)⟩
  -- combinations of the new templates are combinations of the old ones
  let m (x : X) := mixedCoefficient e (χ · x)
  have hR (x c) : ∑ l, c l • structureAt (R' l) x = ∑ j, m x c j • structureAt (R j) x :=
    sum_mixedCoefficient_smul e (χ · x) c fun j => structureAt (R j) x
  have hm (t u k p x) : m x (D'.label t u k p) = fun j =>
      (1 - s t u) * D.label t u k p j + s t u * ∑ a, χ a x * b a t u k j := by
    refine funext fun j => (Fintype.sum_option _).trans ?_
    simp only [hD', e.apply_symm_apply, Option.elim, one_mul, Finset.mul_sum, mul_left_comm]
  obtain ⟨r₁, hr₁, hu⟩ : ∃ r > 0, ∀ t u k p c, ‖c - D'.label t u k p‖ ≤ r →
      ‖c‖ ≤ r⁻¹ ∧ ∀ x, IsUnit (1 + ∑ l, c l • structureAt (R' l) x : E →L[ℝ] E) := by
    obtain ⟨δ, hδ, h1⟩ := exists_forall_isWithin_sum hJ hσ hσ' hΓ.isWindowed.isTemplate
      (by norm_num : (0 : ℝ) < 1 / 4)
    refine ⟨min (min r₀ δ / 2) (1 + r₀⁻¹)⁻¹, by positivity, fun t u k p c hc => ⟨?_, fun x => ?_⟩⟩
    · have h2 : (1 + r₀⁻¹)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simpa using hr₀.le)
      refine (norm_le_norm_add_norm_sub' c (D'.label t u k p)).trans
        (.trans ?_ ((le_inv_comm₀ (by positivity) (by positivity)).1 (min_le_right _ _)))
      linarith [hB' t u k p, hc.trans (min_le_right _ _)]
    have h2 : ‖m x (D'.label t u k p) - m x c‖ ≤ min r₀ δ := by
      rw [norm_sub_rev]
      linarith [norm_mixedCoefficient_sub_le e (hχ0 · x) (hχ1 x) c (D'.label t u k p),
        hc.trans (min_le_left _ _)]
    rw [hR]
    by_cases hs0 : s t u = 0
    · refine (h₀ t u k p (m x c) ?_).2 x
      rw [norm_sub_rev]
      simpa [hm, hs0] using h2.trans (min_le_left _ _)
    have ht : t ∈ Icc (0 : ℝ) 1 := by_contra fun h => hs0 (hst t h u)
    have h3 := h1 t ht _ _ (h2.trans (min_le_right _ _)) x
    rw [hm] at h3
    have h4 := (isWithin_iff_structureNorm (hσ t) (by norm_num)).1 (isWithin_two_mul (hσ t) h3
      (isWithin_mixed (hσ t) (by norm_num) (hD t ht u k · x) (hbD · t u k) (hχ0 · x) (hχ1 x)
        (hs' t u) p))
    refine isUnit_one_add_of_le (p := structureNorm (hσ t) x) (η := 2 * (1 / 4))
      (fun _ => eq_zero_of_structureNorm_eq_zero (hσ t)) (by norm_num) fun v => ?_
    have h5 := h4 v
    rw [sub_zero] at h5
    exact h5
  let Γ₁ := D'.family Γ.number_pos hR'.isTemplate hσ (fun t => (hJ t).isAlmostComplexStructure)
    (fun t => (hJ₀ t).isAlmostComplexStructure) (fun t K hK ε hε => eventually_isWithin
      (hJ t).isAlmostComplexStructure (hσ t) (hJ₀ t) hK hε) fun t u k p =>
        (hu t u k p _ (by simpa using hr₁.le)).2
  have hsum (t u) (k : Fin Γ.number) (p x) : ∑ l, D'.label t u k p l • structureAt (R' l) x =
      ∑ j, ((1 - s t u) * D.label t u k p j + s t u * ∑ a, χ a x * b a t u k j) •
        structureAt (R j) x := (hR x _).trans (by rw [hm])
  have h₁ (t u) (k : Fin Γ.number) (p x) : Γ₁.branch t u k p x = conjugateStructure (E := E)
      (structureAt (J₀ t) x) (∑ j, ((1 - s t u) * D.label t u k p j +
        s t u * ∑ a, χ a x * b a t u k j) • structureAt (R j) x) :=
    congrArg (conjugateStructure (E := E) (structureAt (J₀ t) x)) (hsum t u k p x)
  have h₂ (t u) (h : 0 < ρ t u) (h' : s t u = 0) (k : Fin Γ.number) :
      Γ₁.branch t u k = Γ.branch t u k := by
    refine funext fun p => funext fun x => ?_
    rw [h₁, hΓ.branch_eq t u h]
    simp only [h', sub_zero, one_mul, zero_mul, add_zero]
    rfl
  refine ⟨.glue (Γ := Γ) (Γ₁ := Γ₁) rfl hρ hr fun t u h h' => h₂ t u h (hsρ t u h'.le), rfl, _, R',
    _, D', ⟨hR', ⟨r₁, hr₁, hu⟩, fun t u h k p => congrFun (if_pos h) p⟩, fun t u h k =>
      ite_eq_right_iff.2 fun h' => h₂ t u h' h k, fun t u h k p q => funext fun l => ?_,
        hsum, fun t u h k p x => (congrFun (congrFun (if_pos h) p) x).trans (h₁ t u k p x)⟩
  refine (hD' t u k p l).trans (.trans ?_ (hD' t u k q l).symm)
  rcases (e l).1 with _ | a <;> simp [h]

end BareCurves
