/-
Holomorphic curves that turn round a closed orbit as often as they can.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.SheetedEnd.NoBranching
import Canon.Lemmas.EmbeddedContact.SheetedEnd.RotationBound
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitCurve

/-!
# Curves that turn round a closed orbit as often as possible

Near a closed orbit the ends of a holomorphic curve are the graph of a function with several values.
The number of times that these turn round the orbit is bounded, and it grows where the curve meets
the cylinder over the orbit. So a curve for which it is the largest possible one does not meet the
cylinder.

## Main results

* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_isWeightedCurve_union`: the union of two
  holomorphic curves.
* `EmbeddedContact.Ends.IsFibredChart.ne_zero_of_hasWinding`
-/

open Filter Function Manifold3 Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

namespace Ends

/-- Two families with the same values, of which one is injective, and not more than the other. -/
theorem exists_equiv_of_card_le {ι κ X : Type*} [Fintype ι] [Fintype κ]
    (hc : Fintype.card κ ≤ Fintype.card ι) {f : ι → X} {g : κ → X} (hf : Injective f)
    (h : range g = range f) : ∃ σ : ι ≃ κ, ∀ i, g (σ i) = f i := by
  choose σ hσ using fun i => h.ge (mem_range_self i)
  have h1 : Injective σ := fun i j hij => hf (by rw [← hσ, ← hσ, hij])
  exact ⟨.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2
    ⟨h1, (Fintype.card_le_of_injective σ h1).antisymm hc⟩), hσ⟩

/-- The product of the differences with one more value zero. -/
theorem pairProduct_elim {ι : Type*} [Fintype ι] (y : ι → ℂ) :
    pairProduct (fun o : Option ι => o.elim 0 y) =
      (-1) ^ Fintype.card ι * ((∏ i, y i) * ∏ i, y i) * pairProduct y := by
  classical
  simp only [pairProduct, Finset.prod_filter, Fintype.prod_prod_type, Fintype.prod_option,
    Option.elim_none, Option.elim_some, ne_eq, not_true_eq_false, if_false, reduceCtorEq,
    not_false_eq_true, if_true, Option.some.injEq, Finset.prod_mul_distrib, zero_sub, sub_zero]
  rw [Finset.prod_neg]
  simp
  ring

/-- The winding of the differences with one more value zero. -/
theorem HasWinding.pairProduct_insert {n m : ℕ} {y : ℝ → Fin n → ℂ} {Y : ℝ → Fin m → ℂ}
    (hm : m ≤ n + 1) (hy : ∀ t, Injective (y t)) (hY : ∀ t, range (Y t) = insert 0 (range (y t)))
    {W W' : ℤ} (hW : HasWinding (fun t => ∏ i, y t i) 1 W)
    (hW' : HasWinding (fun t => pairProduct (y t)) 1 W') :
    HasWinding (fun t => pairProduct (Y t)) 1 (W + W + W') := by
  have h1 (t : ℝ) : pairProduct (Y t) =
      (-1) ^ n * ∏ k : Fin 3, ![fun t => ∏ i, y t i, fun t => ∏ i, y t i,
        fun t => pairProduct (y t)] k t := by
    have h0 (i : Fin n) : y t i ≠ 0 := Finset.prod_ne_zero_iff.1 (hW.1 t) i (Finset.mem_univ i)
    have h1 : Injective fun o : Option (Fin n) => o.elim 0 (y t) := by
      rintro (_ | i) (_ | j) hij
      exacts [rfl, absurd hij.symm (h0 j), absurd hij (h0 i), congrArg some (hy t hij)]
    obtain ⟨σ, hσ⟩ := exists_equiv_of_card_le (by simpa using hm) h1 ((hY t).trans (by
      ext z
      simp [Option.exists, eq_comm]))
    rw [← pairProduct_comp σ]
    simp only [hσ]
    rw [pairProduct_elim, Fintype.card_fin, Fin.prod_univ_three, mul_assoc]
    rfl
  simp only [h1]
  refine HasWinding.const_mul ?_ (pow_ne_zero n (neg_ne_zero.2 one_ne_zero))
  have h2 := HasWinding.prod (T := 1) (k := ![W, W, W']) (f := ![fun t => ∏ i, y t i,
    fun t => ∏ i, y t i, fun t => pairProduct (y t)]) fun k => by
      fin_cases k
      exacts [hW, hW, hW']
  rwa [Fin.sum_univ_three] at h2

end Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {σ : ℤˣ} {C : Set M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {u v : Parametrisation M}

/-- **The union of two curves** is a curve with multiplicities. -/
theorem Parametrisation.IsTamedCurve.exists_isWeightedCurve_union (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (hu : u.IsTamedCurve α X) (hv : v.IsTamedCurve α X) :
    ∃ w, IsWeightedCurve X univ w ∧ {x | w x ≠ 0} = u.image ∪ v.image := by
  have h (k : Bool) : (bif k then u else v).IsTamedCurve α X := by
    cases k
    exacts [hv, hu]
  choose c hc using fun k => exists_isIntersectionCount hα he (h k)
  have h1 (k : Bool) : ∃ p m, (bif k then u else v).HasEnds α p m := by
    have h := (h k).2.2.2.2.2.2.1
    choose! σ C k h using h
    exact ⟨_, _, σ, C, k, h, rfl, rfl⟩
  choose p m hpm using h1
  obtain ⟨N, d, A, φ, ht⟩ := exists_isTiledCurrent hα he hX (n := fun _ : Bool => 1) (by simp)
    (u := fun k => bif k then u else v) fun k => ⟨h k, hpm k, hc k⟩
  have h2 : ⋃ k : Bool, (bif k then u else v).image = u.image ∪ v.image := iSup_bool_eq
  rw [h2] at ht
  obtain ⟨w, hw, hwu, -⟩ := ht.exists_tendstoCurve hα hX
    ((hu.isClosed_image hα).union (hv.isClosed_image hα))
  exact ⟨w, hw, hwu⟩

/-- **A curve that turns round a closed orbit** as often as it can does not meet the cylinder over
the orbit. -/
theorem Ends.IsFibredChart.ne_zero_of_hasWinding (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hX : IsTamedStructure α X)
    (hv : v.IsTamedCurve α X) (hΦ : Ends.IsFibredChart α X σ C K Φ)
    (hn : ∀ N, Ends.IsNondegenerateTube N K) {θ : ℝ} (hθ : Ends.HasRotation K θ) {s₀ s₁ : ℝ} {d : ℕ}
    {y : ℝ × ℝ → Fin d → ℂ} {y' : ℝ × ℝ → Fin d → ℝ × ℝ →L[ℝ] ℂ} (hy : Ends.IsSheeted K s₀ y y')
    (hyv : ∀ x : ℝ × ℝ, s₀ < x.1 → Injective (y x) ∧
      {z | ‖z‖ < 1 / 2 ∧ Φ (x.1, x.2, z) ∈ v.image} = range (y x))
    (hr : ∀ x : ℝ × ℝ, s₀ < x.1 → ∀ i, ‖y x i‖ ≤ 1 / 4) {W : ℤ}
    (hW : ∀ s, s₀ < s → Ends.HasWinding (fun t => Ends.pairProduct (y (s, t))) 1 W)
    (hs : s₀ < s₁) (hs₁ : Ends.HasWinding (fun t => ∏ i, y (s₁, t) i) 1 ⌊d * θ⌋) {x : ℝ × ℝ}
    (hx : s₁ ≤ x.1) (i : Fin d) : y x i ≠ 0 := by
  have hK := hΦ.toIsFibredTube
  obtain ⟨γ, T, hγ, hC, -⟩ := hΦ.exists_isReebOrbit
  obtain ⟨w, hw, hwC, -⟩ := exists_isTamedCurve_cylinder hα hX (C := C) ⟨γ, T, hγ, hC⟩
  obtain ⟨m, hm, hmv⟩ := hv.exists_isWeightedCurve_union hα he hX hw
  rw [hwC] at hmv
  have hm' {s t : ℝ} {z : ℂ} (hz : ‖z‖ < 1 / 2) :
      m (Φ (s, t, z)) ≠ 0 ↔ z = 0 ∨ Φ (s, t, z) ∈ v.image := by
    refine (Set.ext_iff.1 hmv _).trans (or_comm.trans (or_congr_left ?_))
    exact (and_iff_right trivial).trans (hΦ.mem_iff (p := (s, t, z)) (hz.trans (by norm_num)))
  -- the values and zero as one function
  obtain ⟨k, Y, Y', hY, hYm, -⟩ := hm.exists_isSheetedOn hΦ (isOpen_Ioi (a := s₀))
    isPreconnected_Ioi (r := 1 / 2) (by norm_num) fun s hs t z hz => ⟨trivial, fun h => by
      obtain rfl | h := (hm' hz).1 h
      · norm_num
      · obtain ⟨i, rfl⟩ := (hyv (s, t) hs).2.le ⟨hz, h⟩
        exact (hr (s, t) hs i).trans (by norm_num)⟩
  have hYr (x : ℝ × ℝ) (hx : s₀ < x.1) : range (Y x) = insert 0 (range (y x)) := by
    have h0 : ‖(0 : ℂ)‖ < 1 / 2 := by norm_num
    rw [← hYm x hx, ← (hyv x hx).2]
    refine Subset.antisymm (fun z hz => ((hm' hz.1).1 hz.2).imp_right fun h => ⟨hz.1, h⟩) ?_
    rintro z (rfl | hz)
    exacts [⟨h0, (hm' h0).2 (.inl rfl)⟩, ⟨hz.1, (hm' hz.1).2 (.inr hz.2)⟩]
  have hYs : Ends.IsSheeted K s₀ Y Y' := ⟨hY, tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2
    fun ε hε => by
      filter_upwards [Metric.tendsto_nhds.1 hy.tendsto_zero ε hε,
        tendsto_comap.eventually (eventually_gt_atTop s₀)] with x h1 h2
      obtain h3 | ⟨i, h3⟩ := (hYr x h2).le (mem_range_self j)
      · simpa [h3] using hε
      · exact h3 ▸ (dist_pi_lt_iff hε).1 h1 i⟩
  -- the number of values
  have hcard (x : ℝ × ℝ) (hx : s₀ < x.1) : (range (Y x)).ncard ≤ d + 1 ∧
      ((range (Y x)).ncard = d + 1 ↔ ∀ i, y x i ≠ 0) := by
    have h1 : (range (y x)).ncard = d := by
      rw [← image_univ, ncard_image_of_injective _ (hyv x hx).1, ncard_univ, Nat.card_fin]
    rw [hYr x hx]
    by_cases h0 : (0 : ℂ) ∈ range (y x)
    · rw [insert_eq_of_mem h0, h1]
      obtain ⟨i, hi⟩ := h0
      exact ⟨d.le_succ, iff_of_false d.succ_ne_self.symm fun h => h i hi⟩
    · rw [ncard_insert_of_notMem h0, h1]
      exact ⟨le_rfl, iff_of_true rfl fun i hi => h0 ⟨i, hi⟩⟩
  have hk : k = d + 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hi, hx⟩ := ((hY.eventually_injective (s₁, 0) hs).and (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_fst).mem_nhds hs))).exists
      have h1 := (hcard x hx).1
      rwa [← image_univ, ncard_image_of_injective _ hi, ncard_univ, Nat.card_fin] at h1
    · rw [← (hcard (s₁, 0) hs).2.2 fun i =>
        Finset.prod_ne_zero_iff.1 (hs₁.1 0) i (Finset.mem_univ i)]
      have h1 := ncard_image_le (f := Y (s₁, 0)) finite_univ
      rwa [image_univ, ncard_univ, Nat.card_fin] at h1
  have hne (x : ℝ × ℝ) (hx : s₀ < x.1) (hi : Injective (Y x)) : ∀ i, y x i ≠ 0 := by
    rw [← (hcard x hx).2, ← image_univ, ncard_image_of_injective _ hi, ncard_univ, Nat.card_fin, hk]
  -- the winding number at large heights
  obtain ⟨S, hS⟩ := hYs.exists_forall_injective hK (hn k)
  obtain ⟨V, hV⟩ := hy.exists_hasWinding hK (hn d) (F := fun v => ∏ i, v i) (by fun_prop)
    (fun σ v => Equiv.prod_comp σ v) (by
      filter_upwards [eventually_gt_atTop S, eventually_gt_atTop s₀] with s h1 h2 t
      exact Finset.prod_ne_zero_iff.2 fun i _ => hne (s, t) h2 (hS (s, t) h1) i)
  obtain ⟨s, hsV, hs1, hsx⟩ :=
    (hV.and ((eventually_ge_atTop s₁).and (eventually_ge_atTop x.1))).exists
  obtain rfl : V = ⌊d * θ⌋ := (hy.winding_prod_le_floor hK (hn d) hθ (hs.trans_le hs1) hsV).antisymm
    (hy.toIsSheetedOn.winding_prod_le hK isOpen_Ioi (fun _ h => hs.trans_le h.1) hs1 hs₁ hsV)
  have h4 {s : ℝ} (hs : s₀ < s) (h : Ends.HasWinding (fun t => ∏ i, y (s, t) i) 1 ⌊d * θ⌋) :=
    Ends.HasWinding.pairProduct_insert (Y := fun t => Y (s, t)) hk.le (fun t => (hyv (s, t) hs).1)
      (fun t => hYr (s, t) hs) h (hW s hs)
  exact hne x (hs.trans_le hx) ((hYs.winding_le hK hs hs1 (h4 hs hs₁)
    (h4 (hs.trans_le hs1) hsV)).2 rfl x ⟨hx, hsx⟩) i

end EmbeddedContact
