import Canon.FockGoncharov.DonaldsonThomas.Proofs.Specialisation
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.LeadingTerm

/-!
# The tropical run from limits along curves

If on a curve of every order the limit of a coordinate of a run, with the coordinates outside a
set sent to zero, is led by the inverse of one coordinate, then its tropical run is minus that
basic point.

## Main statements

* `GarsideBaxter.DonaldsonThomas.tropicalXRun_single_eq_of_curves`: the criterion.
-/

open Cluster MvPolynomial Filter Topology

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A function led by two powers with positive coefficients has one order. -/
theorem Leads.exponent_unique {f : ℝ → ℝ} {e d : ℤ} {a b : ℝ} (he : Leads f e a)
    (hd : Leads f d b) (ha : 0 < a) (hb : 0 < b) : e = d := by
  refine sub_eq_zero.1 (eq_zero_of_tendsto_zpow (div_pos hb ha) ?_)
  refine (Filter.Tendsto.div hd he ha.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin, he.eventually_ne_zero ha.ne'] with t (ht : 0 < t) hf
  rw [Pi.div_apply, mul_div_mul_left _ _ hf, ← zpow_sub₀ ht.ne', sub_neg_eq_add, add_comm,
    sub_eq_add_neg]

omit [DecidableEq I] in
/-- A monomial along a curve. -/
theorem leads_monomial {x : ℝ → I → ℝ} {w : I → ℕ} (hx : ∀ j, Leads (fun t => x t j) (w j) 1)
    (c : I → ℤ) :
    Leads (fun t => monomial c (x t)) (∑ j, c j * w j) 1 := by
  have h : Tendsto (fun t => ∏ j, (x t j * t ^ (-(w j : ℤ))) ^ c j) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_finsetProd Finset.univ fun j _ =>
      Filter.Tendsto.zpow₀ (hx j) (c j) (.inl one_ne_zero)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp : ∀ s : Finset I,
      ∏ j ∈ s, t ^ (-(w j : ℤ) * c j) = t ^ (-∑ j ∈ s, c j * w j) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ ht.ne']
      congr 1
      ring
  simp only [monomial, mul_zpow, ← zpow_mul, Finset.prod_mul_distrib, hp]

/-- **Criterion along curves.**  For all positive orders `w` let there be a curve of these orders
along which the coordinate at `i`, with the coordinates outside `J` sent to zero, has a limit that
in absolute value is led by the inverse of the coordinate at `v`.  Then the tropical runs of the
basic points have `-δ v` at `i`. -/
theorem tropicalXRun_single_eq_of_curves {ε : Matrix I I ℤ} (hε : ∀ a b, ε a b = -ε b a)
    (ks : List I) (i : I) {q : MvPolynomial I ℚ} (hq : q ≠ 0) {J : Finset I} {v : I}
    (hcurve : ∀ w : I → ℕ, (∀ j, 0 < w j) → ∃ (x : ℝ → I → ℝ) (R : ℝ → ℝ),
      (∀ j, Leads (fun t => x t j) (w j) 1) ∧
      (∀ᶠ t in 𝓝[>] 0, Tendsto (fun y => xMutationRun ε ks y i)
        (specialisationFilter q J (x t)) (𝓝 (R t))) ∧
      Leads (fun t => |R t|) (-(w v : ℤ)) 1) (l : I) :
    tropicalXRun ε ks (Pi.single l 1) i = -(Pi.single v 1 : I → ℤ) l := by
  set c : I → ℤ := fun l => tropicalXRun ε ks (Pi.single l 1) i
  have hsign : (∀ j, 0 ≤ c j) ∨ ∀ j, c j ≤ 0 :=
    (tropicalXRun_single_pos_or_neg hε ks i).imp (fun h => h.le) fun h => h.le
  obtain ⟨u, hu, hfu⟩ := (hasExponent_run hε ks i).eq_of_tendsto_nhds hsign J
  have key : ∀ w : I → ℕ, (∀ j, 0 < w j) → ∑ j, c j * w j = -(w v : ℤ) := by
    intro w hw
    obtain ⟨x, R, hx, hlim, hR⟩ := hcurve w hw
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, 0 < x t j :=
      eventually_all.2 fun j => (hx j).eventually_pos one_pos
    have hx0 : Tendsto x (𝓝[>] (0 : ℝ)) (positiveOrigin I) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun j => ?_, hpos⟩
      have hp : Tendsto (fun t : ℝ => t ^ w j) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow (hw j).ne'] using
          ((continuous_pow (w j)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine (one_mul (0 : ℝ) ▸ Filter.Tendsto.mul (hx j) hp).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ ht.ne', neg_add_cancel, zpow_zero, mul_one]
    have hRu : ∀ᶠ t in 𝓝[>] (0 : ℝ), monomial c (x t) * u (x t) = |R t| := by
      filter_upwards [hpos, hlim, hR.eventually_ne_zero one_ne_zero] with t ht hlimt hne
      have := neBot_specialisationFilter hq J ht
      have hnn : 0 ≤ R t := by
        refine ge_of_tendsto hlimt ?_
        filter_upwards [(eventually_mem_nhdsWithin : ∀ᶠ y in specialisationFilter q J (x t), _)]
          with y hy
        exact (xMutationRun_pos ks ε hy.1 i).le
      have hR0 : 0 < R t := hnn.lt_of_ne' (abs_ne_zero.1 hne)
      rw [abs_of_pos hR0, ((hfu _ ht).2 (specialisationFilter q J (x t)) (R t)
        (eventually_mem_nhdsWithin.mono fun y hy => hy.1) nhdsWithin_le_nhds hR0 hlimt).2]
    have hmu : Leads (fun t => monomial c (x t) * u (x t)) (∑ j, c j * w j) 1 := by
      refine (mul_one (1 : ℝ) ▸ Filter.Tendsto.mul (leads_monomial hx c) (hu.comp hx0)).congr' ?_
      filter_upwards with t
      simp only [Function.comp_apply]
      ring
    exact (hmu.congr' hRu).exponent_unique hR one_pos one_pos
  set d : I → ℤ := c + Pi.single v 1 with hd
  have hd0 : ∀ w : I → ℕ, (∀ j, 0 < w j) → ∑ j, d j * w j = 0 := fun w hw => by
    simp only [hd, Pi.add_apply, add_mul, Finset.sum_add_distrib, key w hw]
    rw [Finset.sum_eq_single v (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have h1 := hd0 (fun _ => 1) fun _ => one_pos
  have h2 := hd0 (fun j => if j = l then 2 else 1) fun j => by split <;> norm_num
  simp only [apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one, mul_ite, mul_one] at h1 h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h2
  rw [Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj), if_pos rfl] at h2
  refine eq_neg_of_add_eq_zero_left ?_
  change d l = 0
  linarith

end GarsideBaxter.DonaldsonThomas
