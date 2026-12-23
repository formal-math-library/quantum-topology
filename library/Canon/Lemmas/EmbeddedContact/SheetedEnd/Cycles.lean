/-
The ends of functions with several values near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Finite
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GlobalSheets
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GraphCylinder
import Canon.Lemmas.EmbeddedContact.Ends.HalfCylinder
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Mathlib.Data.ZMod.QuotientGroup

/-!
# The ends of functions with several values

Far out the values of a function with several values do not come together. The angle permutes them,
and each cycle of this permutation is a holomorphic half-cylinder over a cover of the orbit.

## Main result

* `EmbeddedContact.Ends.IsSheeted.exists_strands`
-/

open Complex Filter Topology Function Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **The cycles** of a permutation. -/
theorem exists_cycles (π : Equiv.Perm (Fin n)) : ∃ (l : ℕ) (r : Fin l → Fin n) (d : Fin l → ℕ),
    (∀ c, 0 < d c ∧ (π ^ d c) (r c) = r c) ∧
      Bijective fun p : (c : Fin l) × Fin (d c) => (π ^ (p.2 : ℕ)) (r p.1) := by
  classical
  let Q := MulAction.orbitRel.Quotient (Subgroup.zpowers π) (Fin n)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let r (c : Fin (Fintype.card Q)) : Fin n := (e.symm c).out
  let d (c : Fin (Fintype.card Q)) : ℕ := minimalPeriod π (r c)
  have hd (c) : 0 < d c := by
    have := (MulAction.minimalPeriod_pos π (r c)).out
    exact Nat.pos_of_ne_zero this
  have hr (c) (k : ℕ) : (Quotient.mk'' ((π ^ k) (r c)) : Q) = e.symm c := by
    rw [← Quotient.out_eq' (e.symm c), Quotient.eq'', MulAction.orbitRel_apply]
    exact ⟨⟨π ^ k, k, zpow_natCast π k⟩, rfl⟩
  refine ⟨_, r, d, fun c => ⟨hd c, isPeriodicPt_minimalPeriod π (r c)⟩, fun p q h => ?_,
    fun i => ?_⟩
  · obtain ⟨c, k, hk⟩ := p
    obtain ⟨c', k', hk'⟩ := q
    obtain rfl : c = c' := e.symm.injective ((hr c k).symm.trans ((congrArg _ h).trans (hr c' k')))
    obtain rfl : k = k' := iterate_injOn_Iio_minimalPeriod hk hk' h
    rfl
  · have h1 : (Quotient.mk'' i : Q) = e.symm (e (Quotient.mk'' i)) := (e.symm_apply_apply _).symm
    rw [← Quotient.out_eq' (e.symm _), Quotient.eq'', MulAction.orbitRel_apply] at h1
    obtain ⟨⟨g, hg⟩, h1⟩ := h1
    obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 hg
    exact ⟨⟨e (Quotient.mk'' i), k % d _, Nat.mod_lt _ (hd _)⟩,
      (iterate_mod_minimalPeriod_eq (f := π) (n := k)).trans h1⟩

/-- **The monodromy** of the sheets. -/
theorem exists_perm {S : ℝ} {f : Fin n → ℝ × ℝ → ℂ} (hf : ∀ i, ContinuousOn (f i) {x | S < x.1})
    (hi : ∀ x : ℝ × ℝ, S < x.1 → Injective (f · x))
    (hp : ∀ x : ℝ × ℝ, S < x.1 → ∀ i, ∃ j, f i (x + (0, 1)) = f j x) :
    ∃ π : Equiv.Perm (Fin n), ∀ (k : ℕ) (x : ℝ × ℝ) (i : Fin n), S < x.1 →
      f i (x + (0, (k : ℝ))) = f ((π ^ k) i) x := by
  have hU : IsOpen {x : ℝ × ℝ | S < x.1} := isOpen_lt continuous_const continuous_fst
  have hc : IsPreconnected {x : ℝ × ℝ | S < x.1} :=
    (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear S).isPreconnected
  have h0 : ((S + 1, 0) : ℝ × ℝ) ∈ {x : ℝ × ℝ | S < x.1} := lt_add_one S
  have h1 (i : Fin n) : ∃ j, ∀ x : ℝ × ℝ, S < x.1 → f i (x + (0, 1)) = f j x := by
    have h2 (x : ℝ × ℝ) : ∃ j, S < x.1 → f i (x + (0, 1)) = f j x := by
      by_cases hx : S < x.1
      · exact (hp x hx i).imp fun j h _ => h
      · exact ⟨i, fun h => absurd h hx⟩
    choose g hg using h2
    have h3 : ContinuousOn g {x | S < x.1} := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hx1 : S < (x + (0, 1)).1 := by simpa using hx
      have h4 : ContinuousAt (fun x => f i (x + (0, 1))) x :=
        ContinuousAt.comp' ((hf i).continuousAt (hU.mem_nhds hx1)) (by fun_prop)
      have h5 : ∀ᶠ x' in 𝓝 x, ∀ j, j ≠ g x → f i (x' + (0, 1)) ≠ f j x' := by
        refine eventually_all.2 fun j => ?_
        by_cases hj : j = g x
        · exact .of_forall fun _ h => absurd hj h
        · have h6 : f i (x + (0, 1)) - f j x ≠ 0 := fun h =>
            hj (hi x hx ((sub_eq_zero.1 h).symm.trans (hg x hx)))
          filter_upwards [(h4.sub ((hf j).continuousAt (hU.mem_nhds hx))).eventually_ne h6]
            with x' h _ using sub_ne_zero.1 h
      rw [ContinuousAt, nhds_discrete (Fin n), tendsto_pure]
      filter_upwards [h5, hU.mem_nhds hx] with x' h5 hx'
      exact by_contra fun h => h5 _ h (hg x' hx')
    exact ⟨g (S + 1, 0), fun x hx => by rw [hg x hx, hc.constant h3 hx h0]⟩
  choose π hπ using h1
  have h2 : Injective π := fun i i' h => by
    refine hi ((S + 1, 0) + (0, 1)) (by simp) ?_
    simp only [hπ _ _ (show S < ((S + 1, 0) : ℝ × ℝ).1 from h0), h]
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 h2), fun k => ?_⟩
  induction k with
  | zero => simp [Prod.mk_zero_zero]
  | succ k ih =>
    intro x i hx
    have h4 : x + (0, ((k + 1 : ℕ) : ℝ)) = x + (0, (k : ℝ)) + (0, 1) := by
      ext <;> simp [add_assoc]
    rw [h4, hπ i _ (by simpa using hx), ih _ _ hx, pow_succ]
    rfl

/-- **The sheets and their monodromy** far out, where the values are different. -/
theorem IsSheeted.exists_sheets_perm (h : IsSheeted K s₀ y y') {S : ℝ} (hS : s₀ ≤ S)
    (hi : ∀ x : ℝ × ℝ, S < x.1 → Injective (y x)) :
    ∃ (f : Fin n → ℝ × ℝ → ℂ) (π : Equiv.Perm (Fin n)),
      (∀ i, ContDiffOn ℝ ∞ (f i) {x | S < x.1}) ∧ ∀ x : ℝ × ℝ, S < x.1 →
        (∃ σ : Equiv.Perm (Fin n), ∀ i, y x (σ i) = f i x ∧ y' x (σ i) = fderiv ℝ (f i) x) ∧
        ∀ (k : ℕ) i, f i (x + (0, (k : ℝ))) = f ((π ^ k) i) x := by
  obtain ⟨f, hf, hy⟩ := h.exists_sheets_of_convex (isOpen_lt continuous_const continuous_fst)
    (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear S) fun x hx => ⟨hS.trans_lt hx, hi x hx⟩
  have hf1 (x : ℝ × ℝ) (hx : S < x.1) : Injective (f · x) ∧ range (y x) = range (f · x) := by
    obtain ⟨σ, hσ⟩ := hy x hx
    have h1 : (f · x) = y x ∘ σ := funext fun i => (hσ i).1.symm
    rw [h1, σ.surjective.range_comp]
    exact ⟨(hi x hx).comp σ.injective, rfl⟩
  have hpd (x : ℝ × ℝ) : y (x + (0, 1)) = y x := by
    obtain ⟨s, t⟩ := x
    simpa using (h.map_add_one s t).1
  obtain ⟨π, hπ⟩ := exists_perm (fun i => (hf i).continuousOn) (fun x hx => (hf1 x hx).1)
    fun x hx i => by
      have h1 : f i (x + (0, 1)) ∈ range (f · (x + (0, 1))) := mem_range_self i
      rw [← (hf1 _ (by simpa using hx)).2, hpd, (hf1 x hx).2] at h1
      exact h1.imp fun j h => h.symm
  exact ⟨f, π, hf, fun x hx => ⟨hy x hx, fun k i => hπ k x i hx⟩⟩

theorem isFibredTube_pulledBack (hK : IsFibredTube K) {c : ℤ} (hc : c ≠ 0) :
    IsFibredTube (pulledBack c K) where
  toIsTubeStructure := isTubeStructure_pulledBack hK.toIsTubeStructure hc
  apply_fibre p h := by
    simp [pulledBack_apply, stretch_apply, hK.apply_fibre]

/-- Complex slopes in the coordinates of a cover. -/
theorem IsComplexSlope.comp_smul {p : ℝ × ℂ} {L : ℝ × ℝ →L[ℝ] ℂ} {c : ℤ} (hc : c ≠ 0)
    (h : IsComplexSlope K (c * p.1, p.2) L) : IsComplexSlope (pulledBack c K) p ((c : ℝ) • L) := by
  intro v
  obtain ⟨w, hw⟩ := h ((c : ℝ) • v)
  have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.2 hc
  refine ⟨(c : ℝ)⁻¹ • w, ?_⟩
  simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hw
  simp only [pulledBack_apply, stretch_apply, smul_apply, hw, map_smul, inv_smul_smul₀ hc',
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

/-- One sheet over a cover of the half-cylinder. -/
theorem exists_isHalfCylinder_of_sheet (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    {f : ℝ × ℝ → ℂ} {S : ℝ} (hS : 0 ≤ S) (hf : ContDiffOn ℝ ∞ f {x | S < x.1}) {d : ℕ} (hd : 0 < d)
    (hdn : d ≤ n)
    (hp : ∀ x : ℝ × ℝ, S < x.1 → f (x + (0, (d : ℝ))) = f x)
    (h0 : Tendsto f (comap Prod.fst atTop) (𝓝 0))
    (hL : ∀ x : ℝ × ℝ, S < x.1 → IsComplexSlope K (x.2, f x) (fderiv ℝ f x)) :
    ∃ s₁ u, IsHalfCylinder (pulledBack d K) s₁ u ∧ IsSheet u (fun x => f ((d : ℝ) • x)) ∧
      InjOn u {z | s₁ < z.1} := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd' : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hd.ne'
  have hm {x : ℝ × ℝ} (hx : S < x.1) : S < ((d : ℝ) • x).1 :=
    hx.trans_le (le_mul_of_one_le_left (hS.trans hx.le) (Nat.one_le_cast.2 hd))
  have hU : IsOpen {x : ℝ × ℝ | S < x.1} := isOpen_lt continuous_const continuous_fst
  refine exists_isHalfCylinder_of_slope (isFibredTube_pulledBack hK hd') (hn d hd hdn _) (s₀ := S)
    (hf.comp (by fun_prop) fun x hx => hm hx)
    (fun s t hs => by simpa [mul_add] using hp ((d : ℝ) • (s, t)) (hm (x := (s, t)) hs))
    (h0.comp (tendsto_comap_iff.2 (tendsto_comap.const_mul_atTop hd0))) fun x hx => ?_
  have h1 := ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hm hx))).hasFDerivAt
    |>.comp x ((hasFDerivAt_id x).const_smul (d : ℝ))
  have h2 := IsComplexSlope.comp_smul (p := (x.2, f ((d : ℝ) • x))) hd' (hL _ (hm hx))
  have h3 : fderiv ℝ (fun x => f ((d : ℝ) • x)) x = ((d : ℤ) : ℝ) • fderiv ℝ f ((d : ℝ) • x) := by
    refine h1.fderiv.trans ?_
    ext <;> simp
  exact h3 ▸ h2

/-- **The ends** of a function with several values. -/
theorem IsSheeted.exists_strands (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (h : IsSheeted K s₀ y y') : ∃ (l : ℕ) (a : Fin l → ℕ) (g : Fin l → ℝ × ℝ → ℂ) (s₁ : ℝ),
      (∀ c, 0 < a c) ∧ ∑ c, a c = n ∧
      (∀ c, ∃ u, IsHalfCylinder (pulledBack (a c) K) s₁ u ∧ IsSheet u (g c) ∧
        InjOn u {z | s₁ < z.1}) ∧
      ∀ x : ℝ × ℝ, s₁ < x.1 → Injective (y x) ∧ ∃ σ : ((c : Fin l) × Fin (a c)) ≃ Fin n,
        ∀ p, y x (σ p) = strand (g p.1) (a p.1) p.2 x := by
  obtain ⟨S₁, hS₁⟩ := h.exists_forall_injective hK hn
  let S := max (max S₁ s₀) 0
  have hs₀ : s₀ ≤ S := (le_max_right _ _).trans (le_max_left _ _)
  have hi (x : ℝ × ℝ) (hx : S < x.1) : Injective (y x) :=
    hS₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hx)
  obtain ⟨f, π, hf, hy⟩ := h.exists_sheets_perm hs₀ hi
  obtain ⟨l, r, a, ha, hb⟩ := exists_cycles π
  have h0 (i : Fin n) : Tendsto (f i) (comap Prod.fst atTop) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_norm_zero.comp h.tendsto_zero)
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop S)] with x hx
    obtain ⟨σ, hσ⟩ := (hy x hx).1
    exact (hσ i).1 ▸ norm_le_pi_norm (y x) (σ i)
  have hn' : ∑ c, a c = n := by simpa using Fintype.card_congr (Equiv.ofBijective _ hb)
  choose s₁ u hu hus hui using fun c => exists_isHalfCylinder_of_sheet hK hn
    (le_max_right _ _ : 0 ≤ S) (hf (r c)) (ha c).1
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans hn'.le)
    (fun x hx => by rw [(hy x hx).2, (ha c).2])
    (h0 _) fun x hx => by
      obtain ⟨σ, hσ⟩ := (hy x hx).1
      rw [← (hσ _).1, ← (hσ _).2]
      exact h.isComplexSlope x _ (hs₀.trans_lt hx) (hi x hx)
  obtain ⟨S', hS'⟩ := (Set.finite_range s₁).bddAbove
  refine ⟨l, a, _, max S S', fun c => (ha c).1, hn', fun c => ⟨u c, ?_, hus c, ?_⟩, fun x hx => ?_⟩
  · exact (hu c).mono ((hS' (mem_range_self c)).trans (le_max_right _ _))
  · exact (hui c).mono fun z hz => ((hS' (mem_range_self c)).trans (le_max_right _ _)).trans_lt hz
  · have hx' := (le_max_left S S').trans_lt hx
    obtain ⟨⟨σ, hσ⟩, hπ⟩ := hy x hx'
    refine ⟨hi x hx', (Equiv.ofBijective _ hb).trans σ, fun p => ?_⟩
    have h1 : (a p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ha p.1).1.ne'
    refine (hσ _).1.trans ((hπ p.2 (r p.1)).symm.trans (congrArg _ ?_))
    ext <;> simp [h1, mul_div_cancel₀]

end EmbeddedContact.Ends
