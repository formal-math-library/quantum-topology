import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueClass
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Connected.Clopen

/-!
# Moving the vertex along a loop

The value of a local function at a graph with a free loop does not depend on the point at which the
loop starts: a short slide of the start is a change of the loop in a small place after a
reparametrisation.

## Main definitions and results

* `BordismPresentation.StringNets.shiftPath`: the loop started at another time.
* `BordismPresentation.StringNets.IsLocalIn.loopValue_shiftPath`: it gives the same value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

/-- The affine map of the line `x ↦ a * x + b`. -/
noncomputable def lineAffine (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  (a • LinearMap.id).toAffineMap + AffineMap.const ℝ ℝ b

@[simp]
theorem lineAffine_apply (a b x : ℝ) : lineAffine a b x = a * x + b := by
  simp [lineAffine]

/-- The loop `γ` started at the time `s`. -/
noncomputable def shiftPath {α : Type*} (γ : ℝ → α) (s t : ℝ) : α :=
  γ (Int.fract (t + s))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- A free loop started at another time is a free loop. -/
theorem IsFreeLoop.shift {G : GraphData C S} {γ : ℝ → S} (hγ : IsFreeLoop U G γ) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : IsFreeLoop U G (shiftPath γ s) where
  isPLPath := by
    have h₁ : MapsTo (lineAffine 1 s) (Icc 0 (1 - s)) (Icc 0 1) := fun t ht => by
      simp only [lineAffine_apply, one_mul, mem_Icc]
      exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩
    have h₂ : MapsTo (lineAffine 1 (s - 1)) (Icc (1 - s) 1) (Icc 0 1) := fun t ht => by
      simp only [lineAffine_apply, one_mul, mem_Icc]
      exact ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have e₁ : EqOn (shiftPath γ s) (γ ∘ lineAffine 1 s) (Icc 0 (1 - s)) := fun t ht => by
      simp only [comp_apply, lineAffine_apply, one_mul, shiftPath]
      rcases ht.2.eq_or_lt with rfl | hlt
      · simp [hγ.closed]
      · rw [Int.fract_eq_self.2 ⟨by linarith [ht.1, hs.1], by linarith⟩]
    have e₂ : EqOn (shiftPath γ s) (γ ∘ lineAffine 1 (s - 1)) (Icc (1 - s) 1) := fun t ht => by
      simp only [comp_apply, lineAffine_apply, one_mul, shiftPath]
      congr 1
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [ht.1], by linarith [ht.2, hs.2], 1, by push_cast; ring⟩
    show PL.IsPLMap 𝓘(ℝ, ℂ) _
    rw [← Icc_union_Icc_eq_Icc (show 0 ≤ 1 - s by linarith [hs.2])
      (show 1 - s ≤ 1 by linarith [hs.1])]
    exact isPLMap_union isClosed_Icc isClosed_Icc
      (isPLMap_congr (isPLMap_comp_affine hγ.isPLPath _ h₁) e₁)
      (isPLMap_congr (isPLMap_comp_affine hγ.isPLPath _ h₂) e₂)
  closed := by
    rw [shiftPath, shiftPath, add_comm, Int.fract_add_one, zero_add]
  injOn a ha b hb h := by
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hγ.injOn ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h)
    have h1 : (-1 : ℝ) < z := by linarith [ha.1, hb.2]
    have h2 : (z : ℝ) < 1 := by linarith [ha.2, hb.1]
    obtain rfl : z = 0 := by
      have : (-1 : ℤ) < z := by exact_mod_cast h1
      have : z < 1 := by exact_mod_cast h2
      omega
    simp only [Int.cast_zero] at hz
    linarith
  mapsTo _ _ := hγ.mapsTo ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Near the times `s`, `s + 1` a loop is near its point at `s`. -/
theorem eventually_fract_mem {G : GraphData C S} {γ : ℝ → S} (hγ : IsFreeLoop U G γ) {V : Set S}
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hV : V ∈ 𝓝 (γ s)) :
    ∃ δ > 0, δ ≤ 1 / 4 ∧ ∀ u : ℝ, |u - s| < δ ∨ |u - (s + 1)| < δ → γ (Int.fract u) ∈ V := by
  have hc : Continuous fun u : ℝ => γ (Int.fract u) :=
    (continuousOn_iff_continuous_domRestrict.2 hγ.isPLPath.1).comp_fract'' hγ.closed.symm
  have h0 : ∀ᶠ u in 𝓝 s, γ (Int.fract u) ∈ V :=
    hc.tendsto s (by rwa [Int.fract_eq_self.2 hs])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h0
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), min_le_right _ _, fun u hu => ?_⟩
  rcases hu with hu | hu
  · exact hball (lt_of_lt_of_le hu (min_le_left _ _))
  · have := hball (y := u - 1) (show |u - 1 - s| < δ by
      rw [show u - 1 - s = u - (s + 1) by ring]; exact lt_of_lt_of_le hu (min_le_left _ _))
    rwa [Int.fract_sub_one] at this

variable [PivotalCategoryB C] [T2Space S] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {M : Type*} [AddCommGroup M] [Module k M] {W : Set S} {f : ColouredGraph C σ U → M}

/-- **The start of a loop may be moved.** -/
theorem IsLocalIn.loopValue_shiftPath (hf : IsLocalIn k W f) (hC : IsUnitCentral C)
    (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U) (G : ColouredGraph C σ U) (X : C) {γ : ℝ → S}
    (hγW : IsFreeLoop W G.toGraphData γ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    loopValue f G X (shiftPath γ s) = loopValue f G X γ := by
  have hγ := hγW.mono hWU
  have h0 : EqOn (shiftPath γ 0) γ (Icc 0 1) := fun t ht => by
    rw [shiftPath, add_zero]
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp [hγ.closed]
    · rw [Int.fract_eq_self.2 ⟨ht.1, hlt⟩]
  have h0I : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  rw [hf.loopValue_reparam hU G X hγ (hγ.shift h0I) (φ := id) strictMonoOn_id continuousOn_id rfl
    rfl h0]
  refine isPreconnected_Ico.induction₂'
    (fun a b => loopValue f G X (shiftPath γ a) = loopValue f G X (shiftPath γ b)) ?_
    (fun a b c _ _ _ h h' => h.trans h') hs h0I
  intro s₀ hs₀
  -- a small place round the start and a point of the loop away from it
  set q := Int.fract (s₀ + 1 / 2) with hq
  have hqI : q ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hN : ({γ q}ᶜ : Set S) ∈ 𝓝 (γ s₀) := by
    refine isClosed_singleton.isOpen_compl.mem_nhds fun e => ?_
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1
      ((Int.fract_eq_self.2 hs₀).trans (hγ.injOn hs₀ hqI e))
    have h1 : (2 * z + 1 : ℤ) = 0 := by
      exact_mod_cast (by linarith : (2 * (z : ℝ) + 1) = 0)
    omega
  obtain ⟨V, hV, hloc⟩ := hf.exists_nhds_loopValue_eq hC hU hW G X
    (hγW.mapsTo (Ico_subset_Icc_self hs₀)) hN
  obtain ⟨δ, hδ, hδ4, hδV⟩ := eventually_fract_mem hγ hs₀ hV
  -- two starts close to each other
  have key : ∀ a ∈ Ico (0 : ℝ) 1, ∀ b ∈ Ico (0 : ℝ) 1, |a - s₀| < δ / 8 → |b - s₀| < δ / 8 →
      a < b → loopValue f G X (shiftPath γ a) = loopValue f G X (shiftPath γ b) := by
    intro a ha b hb hda hdb hab
    rw [abs_lt] at hda hdb
    set ε := b - a with hεdef
    set η := δ / 3 with hηdef
    have hε : 0 < ε := sub_pos.2 hab
    have hεη : ε < η := by linarith
    have hη : 0 < η := by linarith
    set φ : ℝ → ℝ := fun t => t - ε * min 1 (min (t / η) ((1 - t) / η)) with hφdef
    have hm : StrictMonoOn φ (Icc 0 1) := fun x _ y _ hxy => by
      have h1 : min 1 (min (y / η) ((1 - y) / η)) ≤
          min 1 (min (x / η) ((1 - x) / η)) + (y - x) / η := by
        rw [← min_add_add_right, ← min_add_add_right]
        have : 0 < (y - x) / η := div_pos (sub_pos.2 hxy) hη
        refine min_le_min (by linarith) (min_le_min (le_of_eq ?_) ?_)
        · field_simp
          ring
        · have : (1 - y) / η ≤ (1 - x) / η := by gcongr
          linarith
      have h2 : ε * ((y - x) / η) < y - x := by
        rw [mul_div_assoc', div_lt_iff₀ hη]
        nlinarith
      simp only [hφdef]
      nlinarith
    have hc : ContinuousOn φ (Icc 0 1) := by fun_prop
    have hφ0 : φ 0 = 0 := by simp [hφdef, hη.le]
    have hφ1 : φ 1 = 1 := by simp [hφdef, hη.le]
    have mem : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨hφ0 ▸ hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
        hφ1 ▸ hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
    have hlo : ∀ t ∈ Icc 0 η, φ t = (1 - ε / η) * t := fun t ht => by
      have h1 : t / η ≤ 1 := (div_le_one hη).2 ht.2
      have h2 : t / η ≤ (1 - t) / η := by gcongr; linarith [ht.2]
      simp only [hφdef]
      rw [min_eq_left h2, min_eq_right h1]
      ring
    have hmid : ∀ t ∈ Icc η (1 - η), φ t = t - ε := fun t ht => by
      have h1 : 1 ≤ t / η := (one_le_div hη).2 ht.1
      have h2 : 1 ≤ (1 - t) / η := (one_le_div hη).2 (by linarith [ht.2])
      simp only [hφdef]
      rw [min_eq_left (le_min h1 h2), mul_one]
    have hhi : ∀ t ∈ Icc (1 - η) 1, φ t = (1 + ε / η) * t + -(ε / η) := fun t ht => by
      have h1 : (1 - t) / η ≤ 1 := (div_le_one hη).2 (by linarith [ht.1])
      have h2 : (1 - t) / η ≤ t / η := by gcongr; linarith [ht.1]
      simp only [hφdef]
      rw [min_eq_right h2, min_eq_right h1]
      ring
    set γ' := shiftPath γ b ∘ φ with hγ'
    have hfb := hγ.shift hb
    have hfree : IsFreeLoop U G.toGraphData γ' := by
      refine ⟨?_, by simp [hγ', hφ0, hφ1, hfb.closed], fun x hx y hy h => ?_,
        fun t ht => hfb.mapsTo (mem t ht)⟩
      · have piece : ∀ {l r c d : ℝ}, 0 ≤ l → r ≤ 1 → (∀ t ∈ Icc l r, φ t = c * t + d) →
            PL.IsPLMap 𝓘(ℝ, ℂ) ((Icc l r).domRestrict γ') := fun {l r c d} hl hr hcd => by
          have hA : MapsTo (lineAffine c d) (Icc l r) (Icc 0 1) := fun t ht => by
            rw [lineAffine_apply, ← hcd t ht]
            exact mem t ⟨hl.trans ht.1, ht.2.trans hr⟩
          exact isPLMap_congr (isPLMap_comp_affine hfb.isPLPath _ hA) fun t ht => by
            simp [hγ', hcd t ht]
        show PL.IsPLMap 𝓘(ℝ, ℂ) _
        rw [← Icc_union_Icc_eq_Icc (show 0 ≤ 1 - η by linarith) (show 1 - η ≤ 1 by linarith),
          ← Icc_union_Icc_eq_Icc hη.le (show η ≤ 1 - η by linarith)]
        exact isPLMap_union (isClosed_Icc.union isClosed_Icc) isClosed_Icc
          (isPLMap_union isClosed_Icc isClosed_Icc
            (piece le_rfl (by linarith) (d := 0) fun t ht => by rw [hlo t ht, add_zero])
            (piece hη.le (by linarith) (c := 1) (d := -ε) fun t ht => by
              rw [hmid t ht]; ring))
          (piece (by linarith) le_rfl hhi)
      · have hlt : ∀ z ∈ Ico (0 : ℝ) 1, φ z < 1 := fun z hz =>
          hφ1 ▸ hm (Ico_subset_Icc_self hz) (right_mem_Icc.2 zero_le_one) hz.2
        exact hm.injOn (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy)
          (hfb.injOn ⟨(mem x (Ico_subset_Icc_self hx)).1, hlt x hx⟩
            ⟨(mem y (Ico_subset_Icc_self hy)).1, hlt y hy⟩ h)
    rw [hf.loopValue_reparam hU G X hfb hfree hm hc hφ0 hφ1 fun t _ => rfl]
    refine hloc _ _ (hγ.shift ha) hfree (fun t ht => ?_)
      ⟨Int.fract (s₀ + 1 / 2 - a), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    · rcases le_total t η with hlo' | hlo'
      · have hφt : φ t ∈ Icc 0 η := ⟨(mem t ht).1, by
          rw [hlo t ⟨ht.1, hlo'⟩]
          nlinarith [mul_nonneg (div_nonneg hε.le hη.le) ht.1]⟩
        exact .inr ⟨hδV _ (.inl (abs_lt.2 ⟨by linarith [hφt.1], by linarith [hφt.2]⟩)),
          hδV _ (.inl (abs_lt.2 ⟨by linarith [ht.1], by linarith⟩))⟩
      rcases le_total t (1 - η) with hhi' | hhi'
      · refine .inl ?_
        show γ (Int.fract (φ t + b)) = γ (Int.fract (t + a))
        rw [hmid t ⟨hlo', hhi'⟩, show t - ε + b = t + a by linarith]
      · have hge : 1 - η - ε ≤ φ t := by
          rw [hhi t ⟨hhi', ht.2⟩]
          nlinarith [mul_le_mul_of_nonneg_left (show 1 - t ≤ η by linarith)
            (div_nonneg hε.le hη.le), div_mul_cancel₀ ε hη.ne']
        exact .inr ⟨hδV _ (.inr (abs_lt.2 ⟨by linarith, by linarith [(mem t ht).2]⟩)),
          hδV _ (.inr (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩))⟩
    · simp only [mem_compl_iff, mem_singleton_iff, not_not, shiftPath, hq]
      congr 1
      rw [Int.fract_eq_fract]
      exact ⟨-⌊s₀ + 1 / 2 - a⌋, by rw [Int.fract]; push_cast; ring⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ (show 0 < δ / 8 by linarith))]
    with b hb hd
  have hdb : |b - s₀| < δ / 8 := by rwa [← Real.dist_eq]
  have hds : |s₀ - s₀| < δ / 8 := by rw [sub_self, abs_zero]; linarith
  rcases lt_trichotomy s₀ b with h | rfl | h
  · exact ⟨key _ hs₀ _ hb hds hdb h, (key _ hs₀ _ hb hds hdb h).symm⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨(key _ hb _ hs₀ hdb hds h).symm, key _ hb _ hs₀ hdb hds h⟩

end BordismPresentation.StringNets
