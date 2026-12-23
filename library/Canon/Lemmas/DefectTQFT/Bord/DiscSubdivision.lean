/-
Subdivisions in which small discs round vertices are subcomplexes.
-/
import Canon.Lemmas.DefectTQFT.Bord.Conical
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.PiecewiseLinear.AffineSelection

/-!
# Small discs as subcomplexes

The zeros of piecewise linear functions that are nowhere negative form a subcomplex after a
subdivision.  So two complexes with a homeomorphism that is piecewise linear near finitely many
points have subdivisions in which small discs round these points are subcomplexes that correspond.

## Main result

* `DefectTQFT.StratifiedComplex.exists_disc_subdivision`
-/

open Set Topology Filter PiecewiseLinear

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- After a subdivision, the zeros of finitely many piecewise linear functions that are nowhere
negative form a subcomplex. -/
theorem exists_subdivision_zeros (S : StratifiedComplex L c) {f : S.Space → ℕ → ℝ}
    (hf : Continuous f) (hf0 : ∀ z k, 0 ≤ f z k) {F : Finset ℕ} (hF : ∀ z, ∀ k ∉ F, f z k = 0)
    (hfs : ∀ z, PL.IsAffineSelectionAt Subtype.val f z) :
    ∃ (R : StratifiedComplex L c) (C : R.Space ≃ₜ S.Space) (A : Set (Finset ℕ)),
      (∀ x, S.labelAt (C x) = R.labelAt x) ∧ (∀ x, IsPLAt C x) ∧ A ⊆ R.faces ∧
      (∀ s ∈ A, ∀ t ⊆ s, t.Nonempty → t ∈ A) ∧
      ∀ x, R.support x.1 ∈ A ↔ ∃ k ∈ F, f (C x) k = 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_global_selection f hfs
  obtain ⟨R, g, C, hC, hlab, hg, hlin, -⟩ := exists_linear_subdivision S f hf F hF B hB
  refine ⟨R, C, {s | s ∈ R.faces ∧ ∃ k ∈ F, ∀ z : R.Space, R.support z.1 ⊆ s → f (C z) k = 0},
    hlab, fun x => isAffineSelectionAt_of_evalAt_eq (g := g) (g' := fun k => Pi.single k 1)
      (fun x y h => Subtype.ext ((evalAt_single x).symm.trans (h.trans (evalAt_single y)))) C
      (fun z => (evalAt_single _).trans (hC z)) x, fun s hs => hs.1, ?_, fun x => ?_⟩
  · rintro s ⟨hs, k, hk, hz⟩ t hts ht
    exact ⟨R.isSome_of_subset hs hts ht, k, hk, fun z h => hz z (h.trans hts)⟩
  · refine ⟨fun ⟨_, k, hk, hz⟩ => ⟨k, hk, hz x subset_rfl⟩, fun ⟨k, hk, hx⟩ =>
      ⟨x.2.2.2.1, k, hk, fun z hz => ?_⟩⟩
    let F' : ℕ → ℕ → ℝ := fun i => if hi : g i ∈ S.points then f ⟨g i, hi⟩ else 0
    have hF' : ∀ i ∈ R.support x.1, ∀ z : S.Space, z.1 = g i → f z = F' i := fun i _ z hz => by
      simp only [F', dif_pos (hz ▸ z.2 : g i ∈ S.points)]
      exact congrArg f (Subtype.ext hz)
    have h0 : ∀ i, 0 ≤ F' i k := fun i => by
      by_cases hi : g i ∈ S.points
      · simp only [F', dif_pos hi, hf0]
      · simp [F', hi]
    rw [hlin _ x.2.2.2.1 x subset_rfl F' hF', Finset.sum_apply] at hx
    rw [hlin _ x.2.2.2.1 z hz F' hF', Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (x.2.1 j) (h0 j)).1 hx i hi)).resolve_left (mem_support.1 hi).2

/-- Two complexes with a homeomorphism that is piecewise linear near points that go to vertices
have subdivisions in which small discs round these points are subcomplexes that correspond. -/
theorem exists_disc_subdivision {X Y : StratifiedComplex L c}
    (hY : ∀ s ∈ Y.faces, ∃ t ∈ Y.faces, s ⊆ t ∧ 2 ≤ t.card) (φ : X.Space ≃ₜ Y.Space)
    {V : Set X.Space} (hV : ∀ x ∈ V, ∃ v, (φ x).1 = Pi.single v 1) (hPL : ∀ x ∈ V, IsPLAt φ x) :
    ∃ (X' Y' : StratifiedComplex L c) (C : X'.Space ≃ₜ X.Space) (C' : Y'.Space ≃ₜ Y.Space)
      (A A' : Set (Finset ℕ)),
      (∀ x, X.labelAt (C x) = X'.labelAt x) ∧ (∀ y, Y.labelAt (C' y) = Y'.labelAt y) ∧
      (∀ x, IsPLAt C x) ∧ (∀ y, IsPLAt C' y) ∧ A ⊆ X'.faces ∧ A' ⊆ Y'.faces ∧
      (∀ s ∈ A, ∀ t ⊆ s, t.Nonempty → t ∈ A) ∧ (∀ s ∈ A', ∀ t ⊆ s, t.Nonempty → t ∈ A') ∧
      (∀ x, Y'.support (C'.symm (φ (C x))).1 ∈ A' ↔ X'.support x.1 ∈ A) ∧
      (∀ x, X'.support x.1 ∈ A → IsPLAt φ (C x)) ∧
      (∀ x ∈ V, ∀ᶠ y in 𝓝 (φ x), Y'.support (C'.symm y).1 ∈ A') ∧
      ∀ s ∈ A', ∃ t ∈ A', s ⊆ t ∧ 2 ≤ t.card := by
  classical
  let T : Finset ℕ := {v ∈ Y.vertexFinset | ∃ x ∈ V, (φ x).1 = Pi.single v 1}
  -- the radius
  obtain ⟨r, hr, hr0, hr1⟩ : ∃ r : ℝ, (∀ v ∈ T, ∀ y : Y.Space, 1 - 3 * r < y.1 v →
      IsPLAt φ (φ.symm y)) ∧ 0 < r ∧ r < 1 := by
    refine (((Finset.eventually_all T).2 fun v hv => ?_).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨x, hx, hxv⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨R, hR, -, h⟩ := exists_star_subset hxv (U := φ.symm ⁻¹' {x | IsPLAt φ x})
      (((isOpen_isPLAt φ).preimage φ.symm.continuous).mem_nhds (by simpa using hPL x hx))
    filter_upwards [Ioo_mem_nhdsGT (show 0 < R / 3 by positivity)] with r hr y hy
    exact h y (by linarith [hr.2])
  let f : Y.Space → ℕ → ℝ := fun y =>
    ∑ v ∈ T, max 0 (min r (1 - r - y.1 v)) • (Pi.single v 1 : ℕ → ℝ)
  have hf : ∀ y k, f y k = if k ∈ T then max 0 (min r (1 - r - y.1 k)) else 0 := fun y k => by
    simp [f, Pi.single_apply]
  have hzero : ∀ y, ∀ k ∈ T, f y k = 0 ↔ 1 - r ≤ y.1 k := fun y k hk => by
    rw [hf, if_pos hk, max_eq_left_iff, min_le_iff, or_iff_right hr0.not_ge, sub_nonpos]
  have hfc : Continuous f := continuous_finsetSum _ fun k _ =>
    (continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_apply k).comp continuous_subtype_val)))).smul continuous_const
  have hf0 : ∀ y k, 0 ≤ f y k := fun y k => by
    rw [hf]
    split_ifs
    exacts [le_max_left _ _, le_rfl]
  have hfT : ∀ y, ∀ k ∉ T, f y k = 0 := fun y k hk => by rw [hf, if_neg hk]
  have hfs : ∀ y, PL.IsAffineSelectionAt Subtype.val f y := fun y => by
    have h : ∀ T : Finset ℕ, IsAffineSelectionOn (fun y : ℕ → ℝ =>
        ∑ v ∈ T, max 0 (min r (1 - r - y v)) • (Pi.single v 1 : ℕ → ℝ)) univ := fun T => by
      induction T using Finset.induction_on with
      | empty => simpa using isAffineSelectionOn_const (E := ℕ → ℝ) (0 : ℕ → ℝ) univ
      | insert v T hv ih =>
        simp only [Finset.sum_insert hv]
        exact (((isAffineSelectionOn_const 0 _).max ((isAffineSelectionOn_const r _).min
          ((isAffineSelectionOn_const (1 - r) _).sub (isAffineSelectionOn_affine
            (LinearMap.proj v : (ℕ → ℝ) →ₗ[ℝ] ℝ).toAffineMap _)))).smul_const _).add ih
    obtain ⟨A, hA⟩ := h T
    exact ⟨univ, univ_mem, A, fun y _ => hA y.1 (mem_univ _)⟩
  have hfφ : ∀ x, PL.IsAffineSelectionAt Subtype.val (f ∘ φ) x := fun x => by
    by_cases h : ∃ v ∈ T, 1 - 3 * r < (φ x).1 v
    · obtain ⟨v, hv, h⟩ := h
      have := hr v hv _ h
      rw [φ.symm_apply_apply] at this
      exact (hfs _).comp this φ.continuous.continuousAt
    · push Not at h
      refine PL.isAffineSelectionAt_of_eventually_eq_affine
        (AffineMap.const ℝ (ℕ → ℝ) fun k => if k ∈ T then r else 0) ?_
      have : ∀ᶠ z in 𝓝 x, ∀ v ∈ T, (φ z).1 v < 1 - 2 * r := (Finset.eventually_all T).2 fun v hv =>
        ((continuous_apply v).comp
          (continuous_subtype_val.comp φ.continuous)).continuousAt.eventually
            (gt_mem_nhds (by linarith [h v hv] : (φ x).1 v < 1 - 2 * r))
      filter_upwards [this] with z hz
      funext k
      rw [Function.comp_apply, hf, AffineMap.const_apply]
      split_ifs with hk
      · rw [min_eq_left (by linarith [hz k hk]), max_eq_right hr0.le]
      · rfl
  obtain ⟨Y', C', A', hlab', hC', hA', hsub', hz'⟩ := exists_subdivision_zeros Y hfc hf0 hfT hfs
  obtain ⟨X', C, A, hlab, hC, hA, hsub, hz⟩ := exists_subdivision_zeros X
    (hfc.comp φ.continuous) (fun x => hf0 _) (fun x => hfT _) hfφ
  refine ⟨X', Y', C, C', A, A', hlab, hlab', hC, hC', hA, hA', hsub, hsub',
    fun x => by rw [hz', hz, C'.apply_symm_apply]; rfl, fun x hx => ?_, fun x hx => ?_,
    fun s hs => ?_⟩
  · obtain ⟨k, hk, h0⟩ := (hz x).1 hx
    have := hr k hk (φ (C x)) (by linarith [(hzero _ _ hk).1 h0])
    rwa [φ.symm_apply_apply] at this
  · obtain ⟨v, hv⟩ := hV x hx
    have hvT : v ∈ T := Finset.mem_filter.2 ⟨subset_vertexFinset (φ x).2.2.2.1
      (by rw [support_eq_singleton hv]; exact Finset.mem_singleton_self v), x, hx, hv⟩
    filter_upwards [((continuous_apply v).comp continuous_subtype_val).continuousAt.eventually
      (lt_mem_nhds (by simp [hv, hr0] : 1 - r < (φ x).1 v))] with y hy
    rw [hz', C'.apply_symm_apply]
    exact ⟨v, hvT, (hzero _ _ hvT).2 hy.le⟩
  · by_cases h2 : 2 ≤ s.card
    · exact ⟨s, hs, subset_rfl, h2⟩
    obtain ⟨i, rfl⟩ : ∃ i, s = {i} := Finset.card_eq_one.1 (by
      have := (nonempty_of_mem_faces (hA' hs)).card_pos
      omega)
    obtain ⟨p, hp⟩ : ∃ p : Y'.Space, p.1 = Pi.single i 1 := ⟨⟨_, single_mem_points (hA' hs)⟩, rfl⟩
    obtain ⟨k, hk, h0⟩ := (hz' p).1 (by rwa [support_eq_singleton hp])
    rw [hzero _ _ hk] at h0
    obtain ⟨t, ht, hpt, ht2⟩ := hY _ (C' p).2.2.2.1
    -- another point of the disc in the simplex
    obtain ⟨q, hqt, hqk, hqp⟩ : ∃ q : Y.Space, Y.support q.1 ⊆ t ∧ 1 - r ≤ q.1 k ∧ q ≠ C' p := by
      have hkt : k ∈ t := hpt ((ne_zero_iff_mem_support _ _).1
        (by linarith : 0 < (C' p).1 k).ne')
      obtain ⟨w, hwt, hwk⟩ := Finset.exists_mem_ne ht2 k
      obtain ⟨a, ha⟩ : ∃ a : Y.Space, a.1 = Pi.single k 1 :=
        ⟨⟨_, single_mem_points (mem_vertices_of_mem ht hkt)⟩, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Y.Space, b.1 = Pi.single w 1 :=
        ⟨⟨_, single_mem_points (mem_vertices_of_mem ht hwt)⟩, rfl⟩
      have hat : Y.support a.1 ⊆ t := by simpa [support_eq_singleton ha] using hkt
      have hbt : Y.support b.1 ⊆ t := by simpa [support_eq_singleton hb] using hwt
      by_cases h : a = C' p
      · obtain ⟨γ, hγ⟩ := exists_segment ht hat hbt
        have hr : (γ ⟨r, hr0.le, hr1.le⟩).1 = (1 - r) • a.1 + r • b.1 := hγ _
        refine ⟨γ ⟨r, hr0.le, hr1.le⟩, ?_, ?_, fun hne => ?_⟩
        · rw [support_segment hr0 hr1 hr]
          exact Finset.union_subset hat hbt
        · simp [hr, ha, hb, hwk.symm]
        · have := congrFun (hr.symm.trans (congrArg Subtype.val (hne.trans h.symm))) w
          simp [ha, hb, hwk, hr0.ne'] at this
      · exact ⟨a, hat, by simp [ha, hr0.le], h⟩
    obtain ⟨γ, hγ⟩ := exists_segment ht hpt hqt
    have hγ0 : C'.symm (γ 0) = p := (C'.symm_apply_eq).2 (Subtype.ext (by simp [hγ]))
    obtain ⟨τ, hτ, hτ0⟩ : ∃ τ : unitInterval, 0 < (C'.symm (γ τ)).1 i ∧ τ ∈ Ioi 0 := by
      have h : ∀ᶠ τ in 𝓝 (0 : unitInterval), 0 < (C'.symm (γ τ)).1 i :=
        ((continuous_apply i).comp (continuous_subtype_val.comp
          (C'.symm.continuous.comp γ.continuous))).continuousAt.eventually
            (lt_mem_nhds (by simp [hγ0, hp]))
      have := nhdsGT_neBot_of_exists_gt (a := (0 : unitInterval)) ⟨1, zero_lt_one⟩
      exact ((h.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin).exists
    have hi : i ∈ Y'.support (C'.symm (γ τ)).1 := (ne_zero_iff_mem_support _ _).1 hτ.ne'
    refine ⟨_, (hz' _).2 ⟨k, hk, ?_⟩, Finset.singleton_subset_iff.2 hi, ?_⟩
    · rw [hzero _ _ hk, C'.apply_symm_apply, hγ]
      have := τ.2.1
      have := τ.2.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · by_contra h
      have hsub : Y'.support (C'.symm (γ τ)).1 ⊆ {i} := fun j hj =>
        Finset.mem_singleton.2 (Finset.card_le_one.1 (by omega) j hj i hi)
      have heq : γ τ = C' p := (C'.symm_apply_eq).1
        (Subtype.ext ((eq_single_of_support_subset_singleton _ hsub).trans hp.symm))
      refine hqp (Subtype.ext (funext fun j => mul_left_cancel₀
        (unitInterval.coe_ne_zero.2 hτ0.ne') ?_))
      have := congrFun ((hγ τ).symm.trans (congrArg Subtype.val heq)) j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith

end DefectTQFT.StratifiedComplex
