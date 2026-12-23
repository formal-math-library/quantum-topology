/-
The rotation number of a closed orbit bounds the windings of nearby curves.
-/
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Cycles
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Monotone
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation

/-!
# The rotation number bounds the windings

The values of a function with several values turn round the closed orbit more often as the height
grows. Far out they are the strands of holomorphic half-cylinders, which turn round the orbit at
most as often as its rotation number allows.

## Main result

* `EmbeddedContact.Ends.IsSheeted.winding_prod_le_floor`
-/

open Complex Filter Function Manifold3 Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ s₁ θ : ℝ} {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- **Unique continuation** for a complex graph that contains a part of the cylinder over the
orbit. -/
theorem IsFibredTube.eventually_eq_zero (hK : IsFibredTube K) {f : ℝ × ℝ → ℂ} {x : ℝ × ℝ}
    (hf : ContDiffAt ℝ ∞ f x)
    (hL : ∀ᶠ x' in 𝓝 x, IsComplexSlope K (x'.2, f x') (fderiv ℝ f x'))
    (h0 : x ∈ closure (interior {x | f x = 0})) : ∀ᶠ x' in 𝓝 x, f x' = 0 := by
  obtain ⟨C, hC⟩ := hK.exists_norm_slope_le
  obtain ⟨B, hB⟩ := exists_norm_le_of_periodic hK.isSymmetricLoop.contDiff.continuous
    hK.isSymmetricLoop.periodic
  let e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  obtain ⟨z, rfl⟩ := e.surjective x
  have hx : ∃ᶠ x in 𝓝 (e z), f x ∈ ({0} : Set ℂ) :=
    mem_closure_iff_frequently.1 (closure_mono interior_subset h0)
  have hx0 : f (e z) = 0 := isClosed_singleton.mem_of_frequently_of_tendsto hx hf.continuousAt
  have h1 : ∀ᶠ x' in 𝓝 (e z), ContDiffAt ℝ 2 f x' :=
    (hf.of_le (by norm_cast)).eventually (by simp)
  have h2 : ∀ᶠ x' in 𝓝 (e z), ‖f x'‖ < 1 := by
    have h3 := hf.continuousAt.norm
    rw [ContinuousAt, hx0, norm_zero] at h3
    exact h3.eventually_lt_const one_pos
  have h3 : ∀ᶠ x' in 𝓝 (e z), ‖fderiv ℝ f x'‖ < ‖fderiv ℝ f (e z)‖ + 1 :=
    (hf.continuousAt_fderiv (by simp)).norm.eventually_lt_const (lt_add_one _)
  have he := e.continuous.continuousAt (x := z)
  have h4 : ∀ᶠ z' in 𝓝 z, f (e z') = 0 := by
    refine FloerAnalysis.eventually_zero_of_dbar_le (E := ℂ)
      (J := fun _ => I • ContinuousLinearMap.id ℝ ℂ)
      (C := B + |C| * (‖fderiv ℝ f (e z)‖ + 2))
      (.of_forall fun _ => contDiffAt_const) (.of_forall fun _ v => by simp [← mul_assoc])
      ((he.eventually h1).mono fun z' h => h.comp z' e.contDiff.contDiffAt) ?_ ?_
    · filter_upwards [he.eventually h1, he.eventually h2, he.eventually h3, he.eventually hL]
        with z' h1 h2 h3 h4
      have h5 := hC _ _ _ h2.le h4
      have h6 : HasFDerivAt (fun z => f (e z)) ((fderiv ℝ f (e z')).comp (e : ℂ →L[ℝ] ℝ × ℝ)) z' :=
        (h1.differentiableAt (by simp)).hasFDerivAt.comp z' e.hasFDerivAt
      have h7 : fderiv ℝ f (e z') (1, 0) + I * fderiv ℝ f (e z') (0, 1) =
          fderiv ℝ f (e z') (1, 0) + I * fderiv ℝ f (e z') (0, 1) +
            normalTerm K (e z').2 (f (e z')) - normalTerm K (e z').2 (f (e z')) :=
        (add_sub_cancel_right _ _).symm
      have h8 : fderiv ℝ (fun z => f (e z)) z' 1 + (I • ContinuousLinearMap.id ℝ ℂ)
          (fderiv ℝ (fun z => f (e z)) z' I) =
            fderiv ℝ f (e z') (1, 0) + I * fderiv ℝ f (e z') (0, 1) := by
        rw [h6.fderiv]
        simp [e]
      rw [h8, h7, add_mul]
      refine (norm_sub_le _ _).trans ((add_le_add (h5.trans ?_)
        ((normalTerm K _).le_of_opNorm_le (hB _) _)).trans_eq (add_comm _ _))
      rw [mul_right_comm]
      have h9 : ‖f (e z')‖ + ‖fderiv ℝ f (e z')‖ ≤ ‖fderiv ℝ f (e z)‖ + 2 := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) h9 (by positivity)
        (abs_nonneg C)) (norm_nonneg _)
    · exact (e.toHomeomorph.preimage_closure _).subset.trans
        (closure_mono (e.toHomeomorph.preimage_interior _).subset) h0
  have h5 := e.symm.continuous.continuousAt (x := e z)
  rw [ContinuousAt, e.symm_apply_apply] at h5
  exact (h5.eventually h4).mono fun x hx => by simpa using hx

/-- **Values that are zero** far out are zero at all heights. -/
theorem IsSheeted.exists_forall_exists_eq_zero (hK : IsFibredTube K) (h : IsSheeted K s₀ y y')
    {S : ℝ} (h0 : ∀ x : ℝ × ℝ, S < x.1 → ∃ i, y x i = 0) :
    ∃ t, ∀ s, s₀ < s → ∃ i, y (s, t) i = 0 := by
  obtain ⟨t, ht⟩ := ((h.countable_singular.image Prod.snd).dense_compl ℝ).nonempty
  refine ⟨t, fun s hs => ?_⟩
  let Z : Set (ℝ × ℝ) := {x | ∃ i, y x i = 0}
  have hc : IsPreconnected ((fun s => (s, t)) '' Ioi s₀) :=
    isPreconnected_Ioi.image _ (by fun_prop)
  suffices h1 : (s, t) ∈ interior Z from (interior_subset h1 : (s, t) ∈ Z)
  refine hc.subset_of_closure_inter_subset isOpen_interior ?_ ?_ (mem_image_of_mem _ hs)
  · refine ⟨(max S s₀ + 1, t), mem_image_of_mem _ ((le_max_right S s₀).trans_lt (lt_add_one _)),
      mem_interior.2 ⟨{x | S < x.1}, h0, isOpen_lt continuous_const continuous_fst,
        (le_max_left S s₀).trans_lt (lt_add_one _)⟩⟩
  rintro _ ⟨hx, s, hs, rfl⟩
  have hi : Injective (y (s, t)) := by
    by_contra hi
    exact ht ⟨_, ⟨hs, hi⟩, rfl⟩
  obtain ⟨f, hf, hσ⟩ := h.exists_sheets (s, t) hs hi
  have h1 : ∃ i, f i (s, t) = 0 := by
    by_contra! h1
    have h2 : ∀ᶠ x in 𝓝 (s, t), ∀ i, f i x ≠ 0 :=
      eventually_all.2 fun i => (hf i).continuousAt.eventually_ne (h1 i)
    refine mem_closure_iff_frequently.1 (closure_mono interior_subset hx) ?_
    filter_upwards [h2, hσ] with x h2 ⟨σ, hσ⟩ ⟨i, hi⟩
    refine h2 (σ.symm i) ?_
    rw [← (hσ _).1, σ.apply_symm_apply, hi]
  obtain ⟨i, hi0⟩ := h1
  have h2 : ∀ᶠ x in 𝓝 (s, t), ∀ j, f j x = 0 → f i x = 0 := by
    refine eventually_all.2 fun j => ?_
    obtain rfl | hij := eq_or_ne j i
    · exact .of_forall fun _ => id
    · refine ((hf j).continuousAt.eventually_ne fun hj => hij ?_).mono fun x h h' => absurd h' h
      obtain ⟨σ, hσ⟩ := hσ.self_of_nhds
      exact σ.injective (hi (by rw [(hσ j).1, (hσ i).1, hj, hi0]))
  have h3 : ∀ᶠ x in 𝓝 (s, t), x ∈ Z ↔ f i x = 0 := by
    filter_upwards [h2, hσ] with x h2 ⟨σ, hσ⟩
    refine ⟨fun ⟨j, hj⟩ => h2 (σ.symm j) ?_, fun h => ⟨σ i, (hσ i).1.trans h⟩⟩
    rw [← (hσ _).1, σ.apply_symm_apply, hj]
  have h4 : (s, t) ∈ closure (interior {x | f i x = 0}) := by
    refine mem_closure_iff_frequently.2 ((mem_closure_iff_frequently.1 hx).mp
      (h3.eventually_nhds.mono fun x hx hZ => ?_))
    rw [mem_interior_iff_mem_nhds] at hZ ⊢
    filter_upwards [hx, hZ] with x h h' using h.1 h'
  have h5 : ∀ᶠ x in 𝓝 (s, t), IsComplexSlope K (x.2, f i x) (fderiv ℝ (f i) x) := by
    filter_upwards [hσ, eventually_nhdsWithin_iff.1 (h.eventually_injective (s, t) hs),
      (isOpen_lt continuous_const continuous_fst).mem_nhds hs] with x ⟨σ, hσ⟩ hx hsx
    have hxi : Injective (y x) := by
      obtain rfl | hne := eq_or_ne x (s, t)
      exacts [hi, hx hne]
    simpa only [hσ] using h.isComplexSlope x (σ i) hsx hxi
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hK.eventually_eq_zero (hf i) h5 h4, h3] with x h h' using h'.2 h

/-- The strands of one end together turn round the orbit as often as the end does. -/
theorem IsSheet.eventually_hasWinding_prod_strand {u : ℝ × ℝ → ℝ × ℝ × ℂ} {h : ℝ × ℝ → ℂ}
    (hh : IsSheet u h) {a : ℕ} (ha : 0 < a) {W : ℤ}
    (hW : ∀ᶠ s in atTop, HasWinding (fun t => h (s, t)) 1 W) :
    ∀ᶠ s in atTop, HasWinding (fun t => ∏ k : Fin a, strand h a k (s, t)) 1 W := by
  obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
  have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have h1 := tendsto_id.atTop_div_const ha'
  filter_upwards [h1.eventually hW, h1.eventually_gt_atTop σ₀, hh.eventually_prod_strand ha]
    with s hs hs₀ hp
  refine HasWinding.of_natCast ha ?_ fun t => hp id t
  have h2 (k : Fin a) : HasWinding (fun t => strand h a k (s, t)) a W := by
    have h3 := hs.comp_add_const (fun t => hσ₀ _ t hs₀) 1 (k / a)
    simp only [Nat.cast_one, one_mul, id] at h3
    simpa only [strand, add_div] using h3.comp_div ha'.ne'
  simpa using HasWinding.prod h2

/-- **The rotation number** bounds how often an end turns round the orbit. -/
theorem exists_winding_le_floor (hK : IsTubeStructure K) (hθ : HasRotation K θ) {a : ℕ} (ha : 0 < a)
    (hn : ∀ hS : IsSymmetricLoop (normalTerm (pulledBack a K)), Injective (loopOperator hS))
    {u : ℝ × ℝ → ℝ × ℝ × ℂ} (hu : IsHalfCylinder (pulledBack a K) s₀ u) {h : ℝ × ℝ → ℂ}
    (hh : IsSheet u h) : h =ᶠ[comap Prod.fst atTop] 0 ∨ ∃ W : ℤ, W ≤ ⌊a * θ⌋ ∧
      ∀ᶠ s in atTop, HasWinding (fun t => h (s, t)) 1 W := by
  have hKa : IsTubeStructure (pulledBack a K) :=
    isTubeStructure_pulledBack hK (by exact_mod_cast ha.ne')
  obtain h₁ | ⟨μ₁, e₁, ρ, hμ₁, he₁, heμ₁, hρ, hd⟩ :=
    hu.exists_leading_term hKa (hn _) (isHalfCylinder_cylinder hKa) hh isSheet_cylinder
  · exact .inl h₁
  right
  obtain ⟨W, hW⟩ := exists_hasWinding_eigenvector hKa.isSymmetricLoop he₁ heμ₁
  obtain ⟨Φ, h0, hΦ, hθ⟩ := hθ
  obtain ⟨σ₀, hσ₀⟩ := hh.exists_periodic
  refine ⟨W, ?_, eventually_hasWinding (fun σ τ => hσ₀ σ τ) hρ (by simpa using hd) hW⟩
  have h₁ := hW.two_mul_le (Φ := fun t => Φ (a * t)) hKa.isSymmetricLoop (by simp [h0])
    (hasDerivAt_flow_pulledBack hK hΦ a) he₁ heμ₁ hμ₁
  rw [conleyZehnderIndex_comp_mul (continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt)
    (injective_flow hK.isSymmetricLoop h0 hΦ) (by positivity), hθ a ha] at h₁
  have := Int.ceil_le_floor_add_one (a * θ)
  lia

/-- **The rotation number** bounds how often the values turn round the orbit. -/
theorem IsSheeted.winding_prod_le_floor (hK : IsFibredTube K) (hn : IsNondegenerateTube n K)
    (hθ : HasRotation K θ) (h : IsSheeted K s₀ y y') (hs : s₀ < s₁) {W : ℤ}
    (hW : HasWinding (fun t => ∏ i, y (s₁, t) i) 1 W) : W ≤ ⌊n * θ⌋ := by
  obtain ⟨l, a, g, S, ha, han, hg, hy⟩ := h.exists_strands hK hn
  choose u hu hug _ using hg
  have han' (c : Fin l) : a c ≤ n :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans han.le
  have h1 (c : Fin l) : ∃ W : ℤ, W ≤ ⌊a c * θ⌋ ∧
      ∀ᶠ s in atTop, HasWinding (fun t => g c (s, t)) 1 W := by
    refine (exists_winding_le_floor hK.toIsTubeStructure hθ (ha c) (hn _ (ha c) (han' c)) (hu c)
      (hug c)).resolve_left fun h1 => ?_
    obtain ⟨s₂, h1⟩ := eventually_comap_fst.1 h1
    have ha' : (0 : ℝ) < a c := Nat.cast_pos.2 (ha c)
    obtain ⟨t, ht⟩ := h.exists_forall_exists_eq_zero hK (S := max S (s₂ * a c)) fun x hx => by
      obtain ⟨-, σ, hσ⟩ := hy x ((le_max_left _ _).trans_lt hx)
      exact ⟨_, (hσ ⟨c, 0, ha c⟩).trans
        (h1 _ ((lt_div_iff₀ ha').2 ((le_max_right _ _).trans_lt hx)))⟩
    obtain ⟨i, hi⟩ := ht s₁ hs
    exact hW.1 t (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  choose w hw hgw using h1
  have h2 : ∀ᶠ s in atTop, HasWinding (fun t => ∏ i, y (s, t) i) 1 (∑ c, w c) := by
    filter_upwards [eventually_all.2 fun c => (hug c).eventually_hasWinding_prod_strand (ha c)
      (hgw c), eventually_gt_atTop S] with s hs hS
    convert HasWinding.prod hs using 2 with t
    obtain ⟨-, σ, hσ⟩ := hy (s, t) hS
    rw [← σ.prod_comp, Fintype.prod_sigma]
    simp only [hσ]
  obtain ⟨s, hs2, hs12⟩ := (h2.and (eventually_ge_atTop s₁)).exists
  refine (h.toIsSheetedOn.winding_prod_le hK isOpen_Ioi (fun _ hx => hs.trans_le hx.1) hs12 hW
    hs2).trans ((Finset.sum_le_sum fun c _ => hw c).trans (Int.le_floor.2 ?_))
  push_cast
  refine (Finset.sum_le_sum fun c _ => Int.floor_le _).trans_eq ?_
  rw [← Finset.sum_mul, ← han]
  push_cast
  rfl

end EmbeddedContact.Ends
