/-
Coordinates in which the gaps of a Riemann surface show.
-/
import Canon.Lemmas.ComplementaryLemmas.PoleBasis.PolarMap
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RiemannRoch
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Gaps and coordinates

On a compact connected Riemann surface with handles some order `n - 1` is not that of a pole while
`n` is.  In a suitable coordinate `t` no function with one pole is then `t⁻ⁿ` up to a regular
function.

## Main results

* `ComplementaryLemmas.PoleBasis.exists_coordinate`: the coordinate.
-/

open Filter Module Polynomial RiemannSurface Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComplementaryLemmas.PoleBasis

theorem mobius_aux {a b r z : ℂ} (hz : r + b * (z - a) ≠ 0) :
    1 - b * ((z - a) / (r + b * (z - a))) = r / (r + b * (z - a)) := by
  field_simp
  ring

theorem mobius_aux' {a b r t : ℂ} (ht : 1 - b * t ≠ 0) :
    r + b * (a + r * t / (1 - b * t) - a) = r / (1 - b * t) := by
  field_simp
  ring

/-- The change of coordinates `1 / t = r / (z - a) + b`. -/
def mobius (a b r : ℂ) (hr : r ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun z := (z - a) / (r + b * (z - a))
  invFun t := a + r * t / (1 - b * t)
  source := {z | r + b * (z - a) ≠ 0}
  target := {t | 1 - b * t ≠ 0}
  map_source' z hz := (mobius_aux hz).trans_ne (div_ne_zero hr hz)
  map_target' t ht := (mobius_aux' ht).trans_ne (div_ne_zero hr ht)
  left_inv' z (hz : r + b * (z - a) ≠ 0) := by
    rw [mobius_aux hz]
    generalize r + b * (z - a) = D at hz
    field_simp
    ring
  right_inv' t (ht : 1 - b * t ≠ 0) := by
    rw [mobius_aux' ht]
    generalize 1 - b * t = D at ht
    field_simp
    ring
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun := by fun_prop (disch := simp_all)
  continuousOn_invFun := by fun_prop (disch := simp_all)

theorem mobius_mem_contDiffGroupoid (a b r : ℂ) (hr : r ≠ 0) :
    mobius a b r hr ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · have h : ContDiffOn ℂ ω (fun z => (z - a) / (r + b * (z - a))) {z | r + b * (z - a) ≠ 0} :=
      ContDiffOn.div (by fun_prop) (by fun_prop) fun _ h => h
    exact h.mono fun z hz => hz.1
  · have h : ContDiffOn ℂ ω (fun t => a + r * t / (1 - b * t)) {t | 1 - b * t ≠ 0} :=
      contDiffOn_const.add (ContDiffOn.div (by fun_prop) (by fun_prop) fun _ h => h)
    exact h.mono fun z hz => hz.1

/-- A translation changes the second coefficient. -/
theorem coeff_taylor_natDegree_sub_one {k : Type*} [Field k] {p : k[X]} {n : ℕ}
    (hp : p.natDegree = n + 1) (r : k) :
    (taylor r p).coeff n = p.coeff n + (n + 1) * p.leadingCoeff * r := by
  have h : (hasseDeriv n p).natDegree < 2 := by
    have := natDegree_hasseDeriv_le p n
    omega
  rw [taylor_coeff, eval_eq_sum_range' h, Finset.sum_range_succ, Finset.sum_range_one,
    hasseDeriv_coeff, hasseDeriv_coeff, leadingCoeff, hp]
  simp [add_comm 1 n]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
variable {c c' : BoundaryCoordinates X 1} {p : ℂ[X]} {f : X → ℂ} {φ : Germ (codiscrete X) ℂ}

/-- The constants are functions without poles. -/
theorem riemannRochSpace_zero_ne_bot [Nonempty X] : riemannRochSpace (0 : X →₀ ℤ) ≠ ⊥ := by
  obtain ⟨Q⟩ := ‹Nonempty X›
  have h1 : MeromorphicOn (fun _ : X => (1 : ℂ)) univ := fun _ _ => MeromorphicAt.const 1 _
  refine (Submodule.ne_bot_iff _).2
    ⟨((fun _ => 1 : X → ℂ) : Germ (codiscrete X) ℂ), ?_, fun h => ?_⟩
  · exact (coe_mem_riemannRochSpace h1).2 fun x => by
      simp [order, Function.comp_def, meromorphicOrderAt_const]
  · have h2 := tendsto_punctured (e := (chartAt ℂ Q).symm) (mem_chart_target ℂ Q)
    rw [(chartAt ℂ Q).left_inv (mem_chart_source ℂ Q)] at h2
    have := h2.neBot
    obtain ⟨x, hx⟩ := (eventuallyEq_nhdsNE (g := 0) (Germ.coe_eq.1 h) Q).exists
    exact one_ne_zero hx

/-- On a surface with handles some order is not that of a pole, and the next one is. -/
theorem exists_gap [CompactSpace X] [ConnectedSpace X] (hX : 0 < finrank ℂ (holomorphicOneForms X))
    (Q : X) : ∃ k : ℕ, riemannRochSpace (Finsupp.single Q (k + 1 : ℤ)) ≤
        riemannRochSpace (Finsupp.single Q (k : ℤ)) ∧
      ¬ riemannRochSpace (Finsupp.single Q (k + 2 : ℤ)) ≤
        riemannRochSpace (Finsupp.single Q (k + 1 : ℤ)) := by
  by_contra! h
  obtain ⟨c, hc⟩ := exists_forall_finrank_riemannRochSpace (X := X)
  have hd : ∀ k : ℕ, (c ≤ k) → (finrank ℂ (riemannRochSpace (Finsupp.single Q (k : ℤ))) : ℤ) =
      k + (1 - finrank ℂ (holomorphicOneForms X)) := fun k hk => by
    rw [hc _ (by simpa using hk), Finsupp.degree_single]
  have hfin := fun k : ℕ => finiteDimensional_riemannRochSpace (Finsupp.single Q (k : ℤ))
  have hlarge : ∀ k : ℕ, c ≤ k → ¬ riemannRochSpace (Finsupp.single Q (k + 1 : ℤ)) ≤
      riemannRochSpace (Finsupp.single Q (k : ℤ)) := fun k hk hle => by
    have h1 := hd k hk
    have h2 := hd (k + 1) (by push_cast; omega)
    have h3 := Submodule.finrank_mono hle
    push_cast at h2
    omega
  have hall : ∀ j k : ℕ, c ≤ (k + j : ℕ) → ¬ riemannRochSpace (Finsupp.single Q (k + 1 : ℤ)) ≤
      riemannRochSpace (Finsupp.single Q (k : ℤ)) := fun j => by
    induction j with
    | zero => exact fun k hk => hlarge k hk
    | succ j ih =>
      intro k hk hle
      refine ih (k + 1) (by rwa [add_right_comm]) ?_
      have := h k hle
      push_cast
      rwa [add_assoc, one_add_one_eq_two]
  have hge : ∀ k : ℕ, k + 1 ≤ finrank ℂ (riemannRochSpace (Finsupp.single Q (k : ℤ))) := fun k => by
    induction k with
    | zero =>
      have := hfin 0
      rw [zero_add, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      simpa using riemannRochSpace_zero_ne_bot (X := X)
    | succ k ih =>
      refine Nat.succ_le_of_lt (lt_of_le_of_lt ih (Submodule.finrank_lt_finrank_of_lt ?_))
      refine lt_of_le_not_ge (riemannRochSpace_mono (by gcongr; omega)) ?_
      exact_mod_cast hall c.toNat k (by push_cast; omega)
  have h1 := hge c.toNat
  have h2 := hd c.toNat (by omega)
  omega

/-- The functions whose polar part has at most a given degree. -/
theorem IsPolarPart.mem_iff
    (hφ : φ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ)))
    (h : IsPolarPart c φ p) (n : ℕ) :
    φ ∈ riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ)) ↔ p.natDegree ≤ n := by
  classical
  obtain ⟨f, rfl, hf, hfo⟩ := exists_meromorphicOn hφ
  rw [coe_mem_riemannRochSpace hf]
  refine ⟨fun hn => ?_, fun hn x => ?_⟩
  · by_cases hp : p = 0
    · simp [hp]
    · have := hn (c.point 0)
      rw [h.order_eq hf hp, Finsupp.single_eq_same] at this
      norm_cast at this
      omega
  · by_cases hx : x = c.point 0
    · subst hx
      rw [Finsupp.single_eq_same]
      by_cases hp : p = 0
      · exact le_trans (by norm_cast; omega) ((hp ▸ h).order_pos hf).le
      · rw [h.order_eq hf hp]
        norm_cast
        omega
    · rw [Finsupp.single_apply, if_neg (Ne.symm hx), neg_zero]
      exact hfo x hx

omit [RiemannSurface X] in
/-- The change of coordinates translates the polar part. -/
theorem IsPolarPart.taylor (h : IsPolarPart c φ p) {b : ℂ}
    (hc : ∀ w, (c'.coord 0).symm w = (c.coord 0).symm (w / (1 - b * w))) :
    IsPolarPart c' φ (taylor (-b) p) := by
  obtain ⟨f, rfl, hf⟩ := h
  have h1 : Tendsto (fun w : ℂ => w / (1 - b * w)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun w : ℂ => w / (1 - b * w)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
    · have : ∀ᶠ w : ℂ in 𝓝 0, 1 - b * w ≠ 0 :=
        ContinuousAt.eventually_ne (by fun_prop) (by simp)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with w hw hw'
      exact div_ne_zero hw hw'
  refine ⟨f, rfl, (hf.comp h1).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw0 : w ≠ 0 := hw
  rw [Function.comp_apply, hc, taylor_eval, inv_div, sub_div, mul_div_cancel_right₀ _ hw0, one_div,
    ← sub_eq_add_neg]

/-- Two coordinates at a point whose inverses differ by a constant. -/
theorem exists_coordinates (Q : X) : ∃ c c' : BoundaryCoordinates X 1, c.point 0 = Q ∧
    c'.point 0 = Q ∧ ∀ w, (c'.coord 0).symm w = (c.coord 0).symm (w / (1 - 2⁻¹ * w)) := by
  set e := chartAt ℂ Q
  obtain ⟨r, hr, hre⟩ := Metric.isOpen_iff.1 e.open_target _ (mem_chart_target ℂ Q)
  have hr0 : (r / 3 : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos hr three_pos).ne'
  have key : ∀ b : ℂ, ‖b‖ ≤ 1 / 2 → ∃ c : BoundaryCoordinates X 1, c.point 0 = Q ∧
      c.coord 0 = e.trans (mobius (e Q) b (r / 3) hr0) := fun b hb => by
    refine ⟨⟨fun _ => Q, fun _ => e.trans (mobius (e Q) b (r / 3) hr0), fun _ => ?_, fun _ => ?_,
      fun _ => ?_, fun _ t ht => ?_, fun i j h => (h (Subsingleton.elim i j)).elim⟩, rfl, rfl⟩
    · exact StructureGroupoid.trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas Q)
        (mobius_mem_contDiffGroupoid _ _ _ _)
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨mem_chart_source ℂ Q, ?_⟩
      change (r / 3 : ℂ) + b * (e Q - e Q) ≠ 0
      rwa [sub_self, mul_zero, add_zero]
    · change (e Q - e Q) / _ = 0
      rw [sub_self, zero_div]
    · have h1 : ‖b * t‖ ≤ 1 / 2 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 ht)).trans hb
      have h2 : 1 / 2 ≤ ‖1 - b * t‖ := by
        have := norm_sub_norm_le 1 (b * t)
        rw [norm_one] at this
        linarith
      rw [OpenPartialHomeomorph.trans_target]
      refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h2), hre ?_⟩
      change e Q + r / 3 * t / (1 - b * t) ∈ _
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_div, norm_mul]
      have h3 : ‖(r / 3 : ℂ)‖ = r / 3 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.norm_of_nonneg (by positivity)]
      have h4 : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.1 ht
      rw [h3, div_lt_iff₀ (by linarith)]
      nlinarith [norm_nonneg t]
  obtain ⟨c, hc, hce⟩ := key 0 (by norm_num)
  obtain ⟨c', hc', hce'⟩ := key 2⁻¹ (by norm_num)
  refine ⟨c, c', hc, hc', fun w => ?_⟩
  rw [hce, hce']
  change e.symm (e Q + r / 3 * w / (1 - 2⁻¹ * w)) =
    e.symm (e Q + r / 3 * (w / (1 - 2⁻¹ * w)) / (1 - 0 * (w / (1 - 2⁻¹ * w))))
  rw [zero_mul, sub_zero, div_one, mul_div_assoc]

/-- **A coordinate that shows a gap**: some functions have a pole of order `n`, and none is `t⁻ⁿ`
up to a regular function. -/
theorem exists_coordinate [CompactSpace X] [ConnectedSpace X]
    (hX : 0 < finrank ℂ (holomorphicOneForms X)) : ∃ (c : BoundaryCoordinates X 1) (n : ℕ), 0 < n ∧
      (∃ φ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ)),
        ∃ p, IsPolarPart c φ p ∧ p.natDegree = n) ∧
      ∀ φ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single (c.point 0) (n : ℤ)),
        ∀ a : ℂ, ¬ IsPolarPart c φ (monomial n 1 + C a) := by
  obtain ⟨Q⟩ : Nonempty X := inferInstance
  obtain ⟨k, hk, hk'⟩ := exists_gap hX Q
  obtain ⟨φ, hφ, hφ'⟩ := SetLike.not_le_iff_exists.1 hk'
  have hφ0 : φ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single Q (n : ℤ)) :=
    Submodule.mem_iSup_of_mem (k + 2) (by exact_mod_cast hφ)
  have key : ∀ (c : BoundaryCoordinates X 1) (p : ℂ[X]), c.point 0 = Q → IsPolarPart c φ p →
      p.natDegree = k + 2 ∧ (p.coeff (k + 1) ≠ 0 →
        ∀ ψ ∈ ⨆ n : ℕ, riemannRochSpace (Finsupp.single Q (n : ℤ)), ∀ a : ℂ,
          ¬ IsPolarPart c ψ (monomial (k + 2) 1 + C a)) := by
    rintro c p rfl hp
    have h1 : p.natDegree = k + 2 := le_antisymm ((hp.mem_iff hφ0 _).1 (by exact_mod_cast hφ))
      (not_le.1 fun h => hφ' (by exact_mod_cast (hp.mem_iff hφ0 (k + 1)).2 h))
    refine ⟨h1, fun hpc ψ hψ a h => ?_⟩
    have h2 := hp.add (h.smul (-p.coeff (k + 2)))
    have h3 := h2.mem_iff (add_mem hφ0 (Submodule.smul_mem _ _ hψ))
    have h4 : (p + -p.coeff (k + 2) • (monomial (k + 2) 1 + C a)).natDegree ≤ k := by
      have h5 := (h3 (k + 1)).2 (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
      · exact (h3 k).1 (hk (by exact_mod_cast h5))
      simp only [coeff_add, coeff_smul, coeff_monomial, coeff_C_of_ne_zero (by omega : j ≠ 0)]
      split_ifs with hj'
      · simp [hj']
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j)]
    refine hpc ?_
    have h5 := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h4)
    simpa [coeff_monomial, coeff_C] using h5
  obtain ⟨c, c', hc, hc', hcc⟩ := exists_coordinates Q
  obtain ⟨p, hp⟩ := exists_isPolarPart (c := c) (hc ▸ hφ0)
  have h1 := key c p hc hp
  by_cases h : p.coeff (k + 1) = 0
  · have h2 := key c' _ hc' (hp.taylor hcc)
    refine ⟨c', k + 2, by omega, ⟨φ, hc' ▸ hφ0, _, hp.taylor hcc, h2.1⟩, hc' ▸ h2.2 ?_⟩
    rw [coeff_taylor_natDegree_sub_one h1.1, h, zero_add]
    have h3 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (by
      rintro rfl
      simp at h1)
    have h4 : ((k + 1 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
    exact mul_ne_zero (mul_ne_zero h4 h3) (by norm_num)
  · exact ⟨c, k + 2, by omega, ⟨φ, hc ▸ hφ0, p, hp, h1.1⟩, hc ▸ h1.2 h⟩

end ComplementaryLemmas.PoleBasis
