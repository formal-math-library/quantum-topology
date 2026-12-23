/-
Books are local, and a segment in the plane is a book near each of its points.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Book
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Books are local

A book is invariant under positive multiples, so there is a copy of it in each neighbourhood of its
centre.  Hence it depends only on a neighbourhood of a point whether a filtered space is a book
there.  The plane with a segment and its two end points is a book near each point of the segment.

## Main results

* `CutOpen.IsBookAt.congr`, `CutOpen.IsBookAt.comap`: books are local.
* `CutOpen.IsBookAt.mem_step`: the steps are everything from the dimension of the space on.
* `CutOpen.exists_isBook_segmentSteps`: the plane with a segment.
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification

noncomputable section

namespace CutOpen

/-- A cone is invariant under positive multiples. -/
theorem smul_mem_coneSkeleton_iff {n : ℕ} {F : ℕ → Set (UnitSphere n)} {c : ℝ} (hc : 0 < c) (i : ℕ)
    (y : Euc (n + 1)) : c • y ∈ coneSkeleton F i ↔ y ∈ coneSkeleton F i := by
  cases i with
  | zero => exact smul_eq_zero_iff_right hc.ne'
  | succ i =>
    have h (hy : y ≠ 0) (hcy : c • y ≠ 0) : direction (c • y) hcy = direction y hy := by
      ext1
      simp only [direction, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
      congr 1
      field_simp
    exact ⟨fun H hy => h hy (smul_ne_zero hc.ne' hy) ▸ H _,
      fun H hcy => (h (right_ne_zero_of_smul hcy) hcy).symm ▸ H _⟩

/-- A book is invariant under positive multiples. -/
theorem IsBook.smul_mem_iff {n : ℕ} {G : ℕ → Set (Euc n)} (hG : IsBook G) {c : ℝ} (hc : 0 < c)
    (i : ℕ) (y : Euc n) : c • y ∈ G i ↔ y ∈ G i := by
  induction hG generalizing i with
  | point => exact Iff.rfl
  | @line n G h ih =>
    cases i with
    | zero => exact Iff.rfl
    | succ i =>
      have : (eucProdHomeomorph n (c • y)).1 = c • (eucProdHomeomorph n y).1 := rfl
      show (eucProdHomeomorph n (c • y)).1 ∈ G i ↔ (eucProdHomeomorph n y).1 ∈ G i
      rw [this, ih]
  | wall => exact smul_mem_coneSkeleton_iff hc i y
  | pages hP => exact smul_mem_coneSkeleton_iff hc i y

/-- The steps of a book are everything from its dimension on. -/
theorem IsBook.eq_univ {n : ℕ} {G : ℕ → Set (Euc n)} (h : IsBook G) {i : ℕ} (hi : n ≤ i) :
    G i = univ := by
  induction h generalizing i with
  | point => rfl
  | line _ ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp [prodSkeleton, ih (Nat.succ_le_succ_iff.1 hi)]
  | wall =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp [coneSkeleton]
  | pages =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simp [coneSkeleton]

variable {X : Type*} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X} {n : ℕ}

/-- The steps are everything from the dimension of the space on. -/
theorem IsBookAt.mem_step {x : X} (h : IsBookAt E F n x) {i : ℕ} (hi : n ≤ i) : x ∈ F i := by
  cases h with
  | inner hG hf hE hF => simp [hF, hG.eq_univ hi]
  | outer hG hf hE hF =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp [hF, prodSkeleton, hG.eq_univ (Nat.succ_le_succ_iff.1 hi)]

/-- In each neighbourhood of the origin there is a copy of the space, by positive multiples. -/
theorem exists_isOpenEmbedding_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}
    (hU : U ∈ 𝓝 0) : ∃ σ : V → V, IsOpenEmbedding σ ∧ (∀ y, σ y ∈ U) ∧
      ∀ y, ∃ c : ℝ, 0 < c ∧ σ y = c • y := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨OpenPartialHomeomorph.univBall (0 : V) r,
    (OpenPartialHomeomorph.univBall (0 : V) r).isOpenEmbedding (by simp), fun y => hrU ?_,
    fun y => ?_⟩
  · rw [← OpenPartialHomeomorph.univBall_target (0 : V) hr]
    exact (OpenPartialHomeomorph.univBall (0 : V) r).map_source (by simp)
  · refine ⟨r * (√(1 + ‖y‖ ^ 2))⁻¹, by positivity, ?_⟩
    rw [OpenPartialHomeomorph.univBall, dif_pos hr, mul_smul]
    exact add_zero _

/-- A book is a book inside every neighbourhood of its centre. -/
theorem IsBook.exists_shrinking {G : ℕ → Set (Euc n)} (hG : IsBook G) {U : Set (Euc n)}
    (hU : U ∈ 𝓝 0) : ∃ σ : Euc n → Euc n, IsOpenEmbedding σ ∧ σ 0 = 0 ∧ (∀ y, σ y ∈ U) ∧
      ∀ i y, σ y ∈ G i ↔ y ∈ G i := by
  obtain ⟨σ, hσ, hσU, hσc⟩ := exists_isOpenEmbedding_smul hU
  refine ⟨σ, hσ, ?_, hσU, fun i y => ?_⟩
  · obtain ⟨c, -, hc⟩ := hσc 0
    rw [hc, smul_zero]
  · obtain ⟨c, hc, hcy⟩ := hσc y
    rw [hcy, hG.smul_mem_iff hc]

/-- The product of a book with the half line is one inside every neighbourhood of its centre. -/
theorem IsBook.exists_shrinking_prod {G : ℕ → Set (Euc n)} (hG : IsBook G)
    {U : Set (Euc n × (Ici 0 : Set ℝ))} (hU : U ∈ 𝓝 (0, ⟨0, self_mem_Ici⟩)) :
    ∃ σ : Euc n × (Ici 0 : Set ℝ) → Euc n × (Ici 0 : Set ℝ), IsOpenEmbedding σ ∧
      σ (0, ⟨0, self_mem_Ici⟩) = (0, ⟨0, self_mem_Ici⟩) ∧ (∀ p, σ p ∈ U) ∧
      (∀ p, (σ p).2.1 = 0 ↔ p.2.1 = 0) ∧
      ∀ i p, σ p ∈ prodSkeleton G (Ici 0) i ↔ p ∈ prodSkeleton G (Ici 0) i := by
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
  rw [nhds_subtype_eq_comap, mem_comap] at hW
  obtain ⟨W', hW', hW⟩ := hW
  obtain ⟨σ, hσ, hσ0, hσV, hσG⟩ := hG.exists_shrinking hV
  obtain ⟨τ, hτ, hτW, hτc⟩ := exists_isOpenEmbedding_smul hW'
  have hτ0 (t : ℝ) : 0 ≤ τ t ↔ 0 ≤ t := by
    obtain ⟨c, hc, hct⟩ := hτc t
    rw [hct, smul_eq_mul, mul_nonneg_iff_of_pos_left hc]
  have hτ1 (t : ℝ) : τ t = 0 ↔ t = 0 := by
    obtain ⟨c, hc, hct⟩ := hτc t
    rw [hct]
    exact smul_eq_zero_iff_right hc.ne'
  let τ' (t : (Ici 0 : Set ℝ)) : (Ici 0 : Set ℝ) := ⟨τ t, (hτ0 t).2 t.2⟩
  have hτ' : IsOpenEmbedding τ' := by
    refine ⟨.of_comp ((hτ.continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_subtype_val (hτ.isEmbedding.comp .subtypeVal), ?_⟩
    convert hτ.isOpen_range.preimage continuous_subtype_val using 1
    ext s
    refine ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ?_⟩
    exact ⟨⟨t, (hτ0 t).1 (ht ▸ s.2)⟩, Subtype.ext ht⟩
  refine ⟨Prod.map σ τ', hσ.prodMap hτ', Prod.ext hσ0 (Subtype.ext ((hτ1 0).2 rfl)),
    fun p => hVW ⟨hσV p.1, hW (hτW p.2)⟩, fun p => hτ1 p.2, fun i p => ?_⟩
  cases i with
  | zero => exact Iff.rfl
  | succ i => exact hσG i p.1

/-- A filtration that is a book near the point makes it a point of a book. -/
theorem IsBookAt.of_eventually_inner {G : ℕ → Set (Euc n)} (hG : IsBook G) {f : Euc n → X}
    (hf : IsOpenEmbedding f) (h : ∀ᶠ y in 𝓝 0, f y ∉ E ∧ ∀ i, f y ∈ F i ↔ y ∈ G i) :
    IsBookAt E F n (f 0) := by
  obtain ⟨σ, hσ, hσ0, hσU, hσG⟩ := hG.exists_shrinking h
  have := IsBookAt.inner (E := E) (F := F) hG (hf.comp hσ) (fun y => (hσU y).1) fun i y =>
    ((hσU y).2 i).trans (hσG i y)
  rwa [Function.comp_apply, hσ0] at this

/-- The same at the ends. -/
theorem IsBookAt.of_eventually_outer {G : ℕ → Set (Euc n)} (hG : IsBook G)
    {f : Euc n × (Ici 0 : Set ℝ) → X} (hf : IsOpenEmbedding f)
    (h : ∀ᶠ p in 𝓝 (0, ⟨0, self_mem_Ici⟩), (f p ∈ E ↔ p.2.1 = 0) ∧
      ∀ i, f p ∈ F i ↔ p ∈ prodSkeleton G (Ici 0) i) :
    IsBookAt E F (n + 1) (f (0, ⟨0, self_mem_Ici⟩)) := by
  obtain ⟨σ, hσ, hσ0, hσU, hσ1, hσG⟩ := hG.exists_shrinking_prod h
  have := IsBookAt.outer (E := E) (F := F) hG (hf.comp hσ) (fun p => (hσU p).1.trans (hσ1 p))
    fun i p => ((hσU p).2 i).trans (hσG i p)
  rwa [Function.comp_apply, hσ0] at this

/-- An open subset with the induced steps and ends has the same books. -/
theorem IsBookAt.comap {Y : Type*} [TopologicalSpace Y] {g : Y → X} (hg : IsOpenEmbedding g) {y : Y}
    (h : IsBookAt E F n (g y)) : IsBookAt (g ⁻¹' E) (fun i => g ⁻¹' F i) n y := by
  have hr := hg.isOpen_range.mem_nhds ⟨y, rfl⟩
  generalize hx : g y = x at h hr
  cases h with
  | inner hG hf hE hF =>
    obtain ⟨σ, hσ, hσ0, hσU, hσG⟩ := hG.exists_shrinking (hf.continuous.continuousAt hr)
    choose k hk using hσU
    have hk0 : k 0 = y := hg.injective (by rw [hk, hσ0, hx])
    have hgk : g ∘ k = _ ∘ σ := funext hk
    have := IsBookAt.inner (E := g ⁻¹' E) (F := fun i => g ⁻¹' F i) hG
      (.of_comp _ hg (hgk ▸ hf.comp hσ)) (fun y h => hE (σ y) (hk y ▸ h)) fun i y => by
        rw [← hσG, ← hF, ← hk]; rfl
    rwa [hk0] at this
  | outer hG hf hE hF =>
    obtain ⟨σ, hσ, hσ0, hσU, hσ1, hσG⟩ :=
      hG.exists_shrinking_prod (hf.continuous.continuousAt hr)
    choose k hk using hσU
    have hk0 : k (0, ⟨0, self_mem_Ici⟩) = y := hg.injective (by rw [hk, hσ0, hx])
    have hgk : g ∘ k = _ ∘ σ := funext hk
    have := IsBookAt.outer (E := g ⁻¹' E) (F := fun i => g ⁻¹' F i) hG
      (.of_comp _ hg (hgk ▸ hf.comp hσ)) (fun p => by rw [← hσ1, ← hE, ← hk]; rfl) fun i p => by
        rw [← hσG, ← hF, ← hk]; rfl
    rwa [hk0] at this

/-- Books are local. -/
theorem IsBookAt.congr {E' : Set X} {F' : ℕ → Set X} {x : X} (h : IsBookAt E F n x)
    (he : ∀ᶠ y in 𝓝 x, (y ∈ E ↔ y ∈ E') ∧ ∀ i, y ∈ F i ↔ y ∈ F' i) : IsBookAt E' F' n x := by
  cases h with
  | inner hG hf hE hF =>
    refine .of_eventually_inner hG hf ?_
    filter_upwards [hf.continuous.continuousAt.eventually he] with y hy
    exact ⟨fun h => hE y (hy.1.2 h), fun i => (hy.2 i).symm.trans (hF i y)⟩
  | outer hG hf hE hF =>
    refine .of_eventually_outer hG hf ?_
    filter_upwards [hf.continuous.continuousAt.eventually he] with y hy
    exact ⟨hy.1.symm.trans (hE y), fun i => (hy.2 i).symm.trans (hF i y)⟩

/-- The segment from `0` to `ε` in the plane, with its end points. -/
def segmentSteps (ε : ℝ) : ℕ → Set ℂ
  | 0 => {0, (ε : ℂ)}
  | 1 => (fun r : ℝ => (r : ℂ)) '' Icc 0 ε
  | _ => univ

/-- The segment is symmetric. -/
theorem sub_mem_segmentSteps_iff {ε : ℝ} (i : ℕ) (z : ℂ) :
    ε - z ∈ segmentSteps ε i ↔ z ∈ segmentSteps ε i := by
  match i with
  | 0 =>
    show (ε : ℂ) - z = 0 ∨ (ε : ℂ) - z = ε ↔ z = 0 ∨ z = ε
    rw [sub_eq_zero, sub_eq_self, or_comm, eq_comm (a := (ε : ℂ))]
  | 1 =>
    have (z : ℂ) (h : z ∈ segmentSteps ε 1) : ε - z ∈ segmentSteps ε 1 := by
      obtain ⟨r, hr, rfl⟩ := h
      exact ⟨ε - r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by push_cast; rfl⟩
    exact ⟨fun h => by simpa using this _ h, this z⟩
  | _ + 2 => exact Iff.rfl

/-- Near each point of the segment the plane is a book. -/
theorem exists_isBook_segmentSteps {ε r : ℝ} (hε : 0 < ε) (hr : r ∈ Icc 0 ε) :
    ∃ G : ℕ → Set (Euc 2), IsBook G ∧ ∃ e : Euc 2 ≃ₜ ℂ, e 0 = r ∧
      ∀ᶠ y in 𝓝 0, ∀ i, e y ∈ segmentSteps ε i ↔ y ∈ G i := by
  let e : Euc 2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ y : Euc 2 in 𝓝 0, ‖e y‖ < δ := by
    filter_upwards [Metric.ball_mem_nhds (0 : Euc 2) hδ] with y hy
    rwa [e.norm_map, ← mem_ball_zero_iff]
  -- an end point
  have hend : ∃ G : ℕ → Set (Euc 2), IsBook G ∧
      ∀ᶠ y in 𝓝 0, ∀ i, e y ∈ segmentSteps ε i ↔ y ∈ G i := by
    let p : UnitSphere 1 := ⟨e.symm 1, by simp⟩
    refine ⟨_, .pages (finite_singleton p), ?_⟩
    filter_upwards [hsmall ε hε] with y hy i
    match i with
    | 0 =>
      show e y = 0 ∨ e y = ε ↔ y = 0
      rw [map_eq_zero_iff e e.injective, or_iff_left]
      rintro h
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] at hy
      exact hy.false
    | 1 =>
      show (∃ r ∈ Icc 0 ε, (r : ℂ) = e y) ↔ ∀ h : y ≠ 0, 0 = 0 → direction y h = p
      have hp (h : y ≠ 0) : direction y h = p ↔ e y = ‖e y‖ := by
        rw [Subtype.ext_iff, e.norm_map, ← e.injective.eq_iff]
        show e (‖y‖⁻¹ • y) = e (e.symm 1) ↔ _
        rw [e.map_smul, e.apply_symm_apply, inv_smul_eq_iff₀ (norm_ne_zero_iff.2 h),
          Complex.real_smul, mul_one]
      constructor
      · rintro ⟨r, hr, h⟩ hy0 -
        rw [hp, ← h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
      · intro h
        refine ⟨‖e y‖, ⟨norm_nonneg _, hy.le⟩, ?_⟩
        by_cases hy0 : y = 0
        · simp [hy0]
        · exact ((hp hy0).1 (h hy0 rfl)).symm
    | _ + 2 => exact iff_of_true trivial fun _ h => absurd h (Nat.succ_ne_zero _)
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hr with rfl | rfl | hr
  · obtain ⟨G, hG, h⟩ := hend
    exact ⟨G, hG, e.toHomeomorph, by simp, h⟩
  · obtain ⟨G, hG, h⟩ := hend
    refine ⟨G, hG, e.toHomeomorph.trans (Homeomorph.subLeft (r : ℂ)), by simp, ?_⟩
    filter_upwards [h] with y hy i
    exact (sub_mem_segmentSteps_iff i _).trans (hy i)
  · let e' : Euc 2 ≃ₜ ℂ := (e.toHomeomorph.trans
      (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)).trans (Homeomorph.addLeft (r : ℂ))
    have he0 : e' 0 = r := by simp [e']
    refine ⟨_, .line .wall, e', he0, ?_⟩
    have hre : ∀ᶠ y in 𝓝 0, (e' y).re ∈ Ioo 0 ε := by
      refine (Complex.continuous_re.comp e'.continuous).continuousAt (isOpen_Ioo.mem_nhds ?_)
      simpa [he0] using hr
    filter_upwards [hre] with y hy i
    match i with
    | 0 =>
      refine iff_of_false (fun h => ?_) id
      have h' : e' y = 0 ∨ e' y = ε := h
      rcases h' with h | h <;> simp [h] at hy
    | 1 =>
      show (∃ r ∈ Icc 0 ε, (r : ℂ) = e' y) ↔ (eucProdHomeomorph 1 y).1 = 0
      have him : (e' y).im = y 0 := by
        show ((r : ℂ) + Complex.I * e y).im = y 0
        rw [show e y = y 0 + y 1 * Complex.I from Complex.orthonormalBasisOneI_repr_symm_apply y]
        simp
      have h0 : (eucProdHomeomorph 1 y).1 = 0 ↔ y 0 = 0 :=
        ⟨fun h => congrArg (fun z : Euc 1 => z 0) h, fun h => PiLp.ext fun j => by
          rw [Subsingleton.elim j 0]; exact h⟩
      rw [h0, ← him]
      exact ⟨fun ⟨r, _, h⟩ => by rw [← h, Complex.ofReal_im],
        fun h => ⟨(e' y).re, Ioo_subset_Icc_self hy, Complex.ext rfl h.symm⟩⟩
    | i + 2 => exact iff_of_true trivial fun _ => trivial

end CutOpen
