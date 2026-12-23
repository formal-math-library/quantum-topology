/-
The exteriors of the smooth regular neighbourhoods of one set.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Lemmas.Manifold.RegularBand
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Lemmas.RegularNeighbourhood.Proofs.Uniqueness
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Time

/-!
# Exteriors of regular neighbourhoods

The closed exterior of a smooth regular neighbourhood of a subset of a closed three-manifold depends
on the subset alone: if it is a handlebody for one neighbourhood, then it is one for all of them.

Route: the exteriors of small neighbourhoods which lie in each other in turn are carried to
three-space by the chart of the largest one, which is a handlebody.  There the functions that define
them have nested levels, and nested levels are isotopic.

## Main result

* `Checks.Tunnels.isSmoothHandlebody_closure_compl`: the exteriors of two regular neighbourhoods.
-/

open ComparisonTheorems.RegularNeighbourhood Filter Function Manifold3 Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.Tunnels

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **A handlebody in three-space up to isotopy.**  A compact sublevel set at a regular level which
is isotopic to the standard handlebody is a smooth handlebody. -/
theorem isSmoothHandlebody_sublevel {g : ℕ} {τ : E3 → ℝ} {b : ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hreg : ∀ x, τ x = b → fderiv ℝ τ x ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x | τ x ∈ Icc (b - δ) (b + δ)})
    (h : Surface.IsotopicWithCompactSupport (smoothHandlebody g) {x | τ x ≤ b}) :
    IsSmoothHandlebody g {x | τ x ≤ b} := by
  obtain ⟨F, -, -, -, hF⟩ := h
  set Φ := F 1
  -- a collar of the level
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => τ x - b := (hτ.sub contDiff_const).contMDiff
  obtain ⟨m⟩ := Canon.Chartwise.nonempty_levelModel_of_isCompact
    (.ofVectorSpace (Canon.euclideanOrientation 3)) hg (fun x hx => by
      rw [mfderiv_eq_fderiv, fderiv_sub_const]
      exact hreg x (sub_eq_zero.1 hx)) hδ (hK.of_isClosed_subset
        (isClosed_le hg.continuous.abs continuous_const) fun x hx => by
          have h1 := abs_le.1 (show |τ x - b| ≤ δ from hx)
          constructor <;> linarith)
  have hu : Bridge.IsSideBicollar {x | τ x ≤ b} m.collar := by
    refine .of_interior (isClosed_le hτ.continuous continuous_const) m.isLocalDiffeomorph
      m.injective (fun p t => ?_) fun x hx => ?_
    · rw [← not_lt, ← m.pos_iff p t, sub_pos, not_lt]
      rfl
    · refine interior_maximal (fun y (hy : τ y < b) => le_of_lt hy)
        (isOpen_lt hτ.continuous continuous_const)
        (show τ x < b from lt_of_le_of_ne hx.1 fun h => hx.2 ?_)
      obtain ⟨⟨p, t⟩, rfl⟩ := m.zeros_subset (show τ x - b = 0 from sub_eq_zero.2 h)
      exact ⟨p, by rw [(m.zero_iff p t).1 (sub_eq_zero.2 h)]⟩
  obtain ⟨e, he⟩ := exists_homeomorph_smoothHandlebody_handlebody g
  have hmem : {x | τ x ≤ b} = Φ.symm ⁻¹' smoothHandlebody g := by
    rw [← hF, Φ.image_eq_preimage_symm]
  refine Bridge.isSmoothHandlebody_of_isSideBicollar hu
    ((Φ.symm.subtype fun x => (Set.ext_iff.1 hmem x)).trans e) fun x => ?_
  rw [Homeomorph.trans_apply, ← he]
  have hfr : frontier {x | τ x ≤ b} = Φ.symm ⁻¹' frontier (smoothHandlebody g) := by
    rw [hmem, Φ.symm.preimage_frontier]
  exact Set.ext_iff.1 hfr x

/-- Of nested levels in three-space the one is a handlebody if the other is. -/
theorem isSmoothHandlebody_of_nestedLevels {g : ℕ} {ρ τ : E3 → ℝ} {b' a b c b₁ c₁ : ℝ}
    (H : NestedLevels ρ τ b' a b c b₁ c₁) (h : {x | ρ x ≤ c₁} = smoothHandlebody g) :
    IsSmoothHandlebody g {x | τ x ≤ b} := by
  have h1 : Surface.IsotopicWithCompactSupport {x | ρ x ≤ c} {x | ρ x ≤ c₁} :=
    isotopic_sublevel H.contDiff_left H.lt_left'.le (H.isCompact_left.of_isClosed_subset
      (isClosed_Icc.preimage H.contDiff_left.continuous) fun x hx => hx.2)
      fun x hx => H.regular_left x ⟨H.lt_left.le.trans hx.1, hx.2⟩
  have h2 : Surface.IsotopicWithCompactSupport {x | ρ x ≤ c} {x | τ x ≤ b} := by
    refine H.isotopic fun x hx => ?_
    obtain ⟨G, hG, hG0, hG1, hGr⟩ := H.isProductRegion_component hx
    exact ⟨G, hG.continuous, hG.injective, hG0, hGr, hG1⟩
  have hb : 0 < b₁ - b := sub_pos.2 H.lt_right'
  refine isSmoothHandlebody_sublevel H.contDiff_right (fun x hx => H.regular_right x
    ⟨H.lt_right.le.trans_eq hx.symm, hx.trans_le H.lt_right'.le⟩) hb
    (H.isCompact_right.of_isClosed_subset (isClosed_Icc.preimage H.contDiff_right.continuous)
      fun x hx => ?_) (h ▸ h1.symm.trans h2)
  have h3 : τ x ≤ b + (b₁ - b) := hx.2
  rwa [add_sub_cancel] at h3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

section Transfer

variable {f : E3 → M} {χ : E3 → ℝ} {r : M → ℝ}

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A function on the manifold, carried to three-space by a chart and cut off. -/
theorem contDiff_transfer (hχ : ContDiff ℝ ∞ χ)
    (hf : ∀ y ∈ tsupport χ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y)
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r) : ContDiff ℝ ∞ fun y => -(χ y * r (f y)) := by
  refine (contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun y hy => ?_)).neg
  exact hχ.contMDiff.contMDiffAt.mul
    ((hr (f y)).comp y (hf y (tsupport_mul_subset_left hy)).contMDiffAt)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The function which is carried over is regular where the given one is so. -/
theorem fderiv_transfer_ne_zero {y : E3} (hχ : ∀ᶠ z in 𝓝 y, χ z = 1)
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y) (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hy : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r (f y) ≠ 0) : fderiv ℝ (fun y => -(χ y * r (f y))) y ≠ 0 := by
  have h1 : (fun y => -(χ y * r (f y))) =ᶠ[𝓝 y] fun y => -(r ∘ f) y := by
    filter_upwards [hχ] with z hz
    rw [hz, one_mul, comp_apply]
  rw [h1.fderiv_eq, fderiv_fun_neg, neg_ne_zero, ← mfderiv_eq_fderiv,
    mfderiv_comp y ((hr _).mdifferentiableAt (by simp))
      (hf.contMDiffAt.mdifferentiableAt (by simp))]
  intro h0
  refine hy (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := (hf.bijective_mfderiv (by simp)).2 v
  exact DFunLike.congr_fun h0 w

end Transfer

section Levels

variable [CompactSpace M]

/-- The superlevel sets across a band without critical points are the same handlebodies. -/
theorem isSmoothHandlebody_superlevel_iff {g : ℕ} {r : M → ℝ} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    {a b : ℝ} (hab : a ≤ b) (hreg : ∀ x, r x ∈ Icc a b → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x ≠ 0) :
    IsSmoothHandlebody g {x | a ≤ r x} ↔ IsSmoothHandlebody g {x | b ≤ r x} := by
  obtain ⟨Φ, -, he, hl, -⟩ := Manifold.exists_isotopicThrough_of_regular_band hr hab hreg
  have hΦ : ∀ x, b ≤ r (Φ x) ↔ a ≤ r x := fun x => by
    rw [← not_lt, ← not_lt, lt_iff_le_and_ne, lt_iff_le_and_ne, Ne, he, hl]
  have h1 : Φ '' {x | a ≤ r x} = {x | b ≤ r x} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hΦ x).2 hx
    · exact fun hy => ⟨Φ.symm y, (hΦ _).1 ((Φ.apply_symm_apply y).symm ▸ hy), Φ.apply_symm_apply y⟩
  refine ⟨fun h => h1 ▸ h.image Φ, fun h => ?_⟩
  have h2 := h.image Φ.symm
  rwa [← h1, ← image_comp, show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, image_id] at h2

/-- **The exterior does not depend on the function.**  Two nonnegative functions have the same zeros
and no other critical points near them.  If the points where the one is not small form a handlebody,
then so do those where the other one is not small. -/
theorem isSmoothHandlebody_superlevel {g : ℕ} {ρ τ : M → ℝ} (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ)
    (hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ) (hρ0 : ∀ x, 0 ≤ ρ x) (hτ0 : ∀ x, 0 ≤ τ x)
    (hzero : ∀ x, ρ x = 0 ↔ τ x = 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hρr : ∀ x, ρ x ∈ Ioc 0 ε → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (hτr : ∀ x, τ x ∈ Ioc 0 δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x ≠ 0)
    (h : IsSmoothHandlebody g {x | ε ≤ ρ x}) : IsSmoothHandlebody g {x | δ ≤ τ x} := by
  have hρo : ∀ c, IsOpen {x | ρ x < c} := fun c => isOpen_lt hρ.continuous continuous_const
  have hτo : ∀ b, IsOpen {x | τ x < b} := fun b => isOpen_lt hτ.continuous continuous_const
  have hK : ∀ {r : M → ℝ}, Continuous r → ∀ c, IsCompact {x | r x ≤ c} := fun hr c =>
    (isClosed_le hr continuous_const).isCompact
  -- the levels, from the outside to the inside of the exterior
  obtain ⟨s₁, hs₁, hs₁ε, h1⟩ := exists_sublevel_subset hρ.continuous hρ0 hε (hK hρ.continuous _)
    (hτo δ) fun x hx => ((hzero x).1 hx).trans_lt hδ
  obtain ⟨t₂, ht₂, ht₂δ, h2⟩ := exists_sublevel_subset hτ.continuous hτ0 hδ (hK hτ.continuous _)
    (hρo s₁) fun x hx => ((hzero x).2 hx).trans_lt hs₁
  obtain ⟨s₂, hs₂, hs₂₁, h3⟩ := exists_sublevel_subset hρ.continuous hρ0 hs₁ (hK hρ.continuous _)
    (hτo t₂) fun x hx => ((hzero x).1 hx).trans_lt ht₂
  obtain ⟨t₃, ht₃, ht₃₂, h4⟩ := exists_sublevel_subset hτ.continuous hτ0 ht₂ (hK hτ.continuous _)
    (hρo s₂) fun x hx => ((hzero x).2 hx).trans_lt hs₂
  obtain ⟨s₃, hs₃, hs₃₂, h5⟩ := exists_sublevel_subset hρ.continuous hρ0 hs₂ (hK hρ.continuous _)
    (hτo t₃) fun x hx => ((hzero x).1 hx).trans_lt ht₃
  -- the chart of the largest exterior
  have hH := (isSmoothHandlebody_superlevel_iff hρ ((hs₃₂.trans hs₂₁).trans hs₁ε).le
    fun x hx => hρr x ⟨hs₃.trans_le hx.1, hx.2⟩).2 h
  obtain ⟨f, hf, hinj, himg⟩ := hH
  have hS := isCompact_smoothHandlebody g
  obtain ⟨V, hV, hSV, hVf, hVi⟩ : ∃ V : Set E3, IsOpen V ∧ smoothHandlebody g ⊆ V ∧
      (∀ y ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y) ∧ InjOn f V := by
    obtain ⟨t, ht, hti⟩ := hinj.exists_mem_nhdsSet hS
      (fun y hy => (hf ⟨y, hy⟩).contMDiffAt.continuousAt) fun y hy => (hf ⟨y, hy⟩).exists_injOn
    have hO : IsOpen {y | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y} :=
      isOpen_iff_mem_nhds.2 fun y ⟨Φ, hy, hΦ⟩ =>
        mem_of_superset (Φ.open_source.mem_nhds hy) fun z hz => ⟨Φ, hz, hΦ⟩
    exact ⟨interior t ∩ {y | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f y}, isOpen_interior.inter hO,
      fun y hy => ⟨subset_interior_iff_mem_nhdsSet.2 ht hy, hf ⟨y, hy⟩⟩, fun y hy => hy.2,
      hti.mono (inter_subset_left.trans interior_subset)⟩
  obtain ⟨χ, hχ, hχ1, hχ01, hχV⟩ : ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ᶠ y in 𝓝ˢ (smoothHandlebody g), χ y = 1) ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ V := by
    obtain ⟨L, hL, hSL, hLV⟩ := exists_compact_between hS hV hSV
    obtain ⟨χ, h1, h0, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
      hS.isClosed hSL
    have h2 : support χ ⊆ L := fun y hy => by_contra fun h => hy (h0 y h)
    exact ⟨χ, χ.contMDiff.contDiff, h1, h01, (closure_minimal h2 hL.isClosed).trans hLV⟩
  have hχS : ∀ y ∈ smoothHandlebody g, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy =>
    (eventually_nhdsSet_iff_forall.1 hχ1) y hy
  -- the two functions in three-space
  let cut : (M → ℝ) → E3 → ℝ := fun r y => -(χ y * r (f y))
  have hcutS : ∀ r, ∀ y ∈ smoothHandlebody g, cut r y = -r (f y) := fun r y hy =>
    congrArg Neg.neg ((congrArg (· * r (f y)) (hχS y hy).self_of_nhds).trans (one_mul _))
  have hd : ∀ {r}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r → ContDiff ℝ ∞ (cut r) := fun hr =>
    contDiff_transfer hχ (fun y hy => hVf y (hχV hy)) hr
  have hcut : ∀ {r : M → ℝ}, (∀ x, 0 ≤ r x) → ∀ {s : ℝ}, 0 < s → ∀ {y : E3}, cut r y ≤ -s →
      y ∈ V ∧ s ≤ r (f y) := fun {r} hr {s} hs {y} hy => by
    have h1 : s ≤ χ y * r (f y) := neg_le_neg_iff.1 hy
    exact ⟨hχV (subset_closure fun h => by rw [h, zero_mul] at h1; exact h1.not_gt hs),
      h1.trans (mul_le_of_le_one_left (hr _) (hχ01 y).2)⟩
  have hmem : ∀ y ∈ V, s₃ ≤ ρ (f y) → y ∈ smoothHandlebody g := fun y hy h => by
    obtain ⟨z, hz, hzy⟩ := himg.ge (show f y ∈ {x | s₃ ≤ ρ x} from h)
    exact hVi (hSV hz) hy hzy ▸ hz
  have hρS : ∀ {s}, s₃ ≤ s → ∀ {y}, cut ρ y ≤ -s → y ∈ smoothHandlebody g ∧ s ≤ ρ (f y) :=
    fun hs y hy => by
      have h1 := hcut hρ0 (hs₃.trans_le hs) hy
      exact ⟨hmem y h1.1 (hs.trans h1.2), h1.2⟩
  have hτS : ∀ {t}, t₃ ≤ t → ∀ {y}, cut τ y ≤ -t → y ∈ smoothHandlebody g ∧ t ≤ τ (f y) :=
    fun ht y hy => by
      have h1 := hcut hτ0 (ht₃.trans_le ht) hy
      exact ⟨hmem y h1.1 (not_lt.1 fun h => (h5 _ h.le).not_ge (ht.trans h1.2)), h1.2⟩
  have hset : {y | cut ρ y ≤ -s₃} = smoothHandlebody g := by
    refine Subset.antisymm (fun y hy => (hρS le_rfl hy).1) fun y hy => ?_
    have h1 : s₃ ≤ ρ (f y) := himg.le (mem_image_of_mem f hy)
    exact (hcutS ρ y hy).trans_le (neg_le_neg h1)
  have H : NestedLevels (cut ρ) (cut τ) (-δ) (-s₁) (-t₂) (-s₂)
      (-t₃) (-s₃) := by
    refine ⟨hd hρ, hd hτ, hset ▸ hS, hS.of_isClosed_subset
      (isClosed_le (hd hτ).continuous continuous_const) fun y hy => (hτS le_rfl hy).1,
      fun y hy => ?_, fun y hy => ?_, neg_lt_neg hs₂₁, neg_lt_neg hs₃₂, neg_lt_neg ht₂δ,
      neg_lt_neg ht₃₂, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
      fun y hy => ?_⟩
    · obtain ⟨h6, h7⟩ := hρS le_rfl hy.2
      have h8 := hy.1
      rw [hcutS ρ y h6] at h8
      exact fderiv_transfer_ne_zero (hχS y h6) (hf ⟨y, h6⟩) hρ
        (hρr _ ⟨hs₃.trans_le h7, (neg_le_neg_iff.1 h8).trans hs₁ε.le⟩)
    · obtain ⟨h6, h7⟩ := hτS le_rfl hy.2
      have h8 := hy.1
      rw [hcutS τ y h6] at h8
      exact fderiv_transfer_ne_zero (hχS y h6) (hf ⟨y, h6⟩) hτ
        (hτr _ ⟨ht₃.trans_le h7, neg_le_neg_iff.1 h8⟩)
    · obtain ⟨h6, h7⟩ := hτS (ht₃₂.trans ht₂δ).le hy
      rw [hcutS ρ y h6, neg_lt_neg_iff]
      exact not_le.1 fun h => (h1 _ h).not_ge h7
    · obtain ⟨h6, h7⟩ := hρS (hs₃₂.trans hs₂₁).le hy
      rw [hcutS τ y h6, neg_lt_neg_iff]
      exact not_le.1 fun h => (h2 _ h).not_ge h7
    · obtain ⟨h6, h7⟩ := hτS ht₃₂.le hy
      rw [hcutS ρ y h6, neg_lt_neg_iff]
      exact not_le.1 fun h => (h3 _ h).not_ge h7
    · obtain ⟨h6, h7⟩ := hρS hs₃₂.le hy
      rw [hcutS τ y h6, neg_lt_neg_iff]
      exact not_le.1 fun h => (h4 _ h).not_ge h7
    · obtain ⟨h6, h7⟩ := hτS le_rfl hy
      rw [hcutS ρ y h6, neg_lt_neg_iff]
      exact not_le.1 fun h => (h5 _ h).not_ge h7
  obtain ⟨η, hη, hηi, hη1⟩ := isSmoothHandlebody_of_nestedLevels H hset
  have hηS : ∀ y ∈ smoothHandlebody g, η y ∈ smoothHandlebody g := fun y hy =>
    (hτS ht₃₂.le (hη1.le (mem_image_of_mem η hy))).1
  refine (isSmoothHandlebody_superlevel_iff hτ ht₂δ.le
    fun x hx => hτr x ⟨ht₂.trans_le hx.1, hx.2⟩).1 ⟨f ∘ η, fun y =>
      IsLocalDiffeomorphAt.comp (𝓡 3) M (hη y) (hf ⟨_, hηS y y.2⟩), fun y hy z hz h =>
        hηi hy hz (hinj (hηS y hy) (hηS z hz) h), ?_⟩
  rw [image_comp, hη1]
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (hτS ht₃₂.le hy).2
  · obtain ⟨y, hy, rfl⟩ := himg.ge
      (show x ∈ {x | s₃ ≤ ρ x} from not_lt.1 fun h => (h5 x h.le).not_ge (ht₃₂.le.trans hx))
    exact ⟨y, (hcutS τ y hy).trans_le (neg_le_neg hx), rfl⟩

end Levels

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The exterior of a regular neighbourhood is a superlevel set. -/
theorem closure_compl_sublevel {r : M → ℝ} (hr : Continuous r) {ε : ℝ}
    (hreg : ∀ x, r x = ε → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x ≠ 0) :
    closure {x | r x ≤ ε}ᶜ = {x | ε ≤ r x} := by
  refine Subset.antisymm (closure_minimal (fun x (hx : ¬r x ≤ ε) => (not_le.1 hx).le)
    (isClosed_le continuous_const hr)) fun x hx => ?_
  by_contra h
  have h1 : ∀ᶠ y in 𝓝 x, r y ≤ ε := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact not_not.1 fun h => hy (subset_closure h)
  have h2 : r x = ε := le_antisymm h1.self_of_nhds hx
  exact hreg x h2 (SeibergWitten.HeegaardPlug.mfderiv_eq_zero_of_isLocalExtr
    (.inr (h1.mono fun y hy => hy.trans_eq h2.symm)))

/-- **The exterior does not depend on the regular neighbourhood.**  If the closed exterior of one
smooth regular neighbourhood of a subset of a closed three-manifold is a handlebody, then so is that
of every other one, and it has the same genus. -/
theorem isSmoothHandlebody_closure_compl [CompactSpace M] {X N N' : Set M} {g : ℕ}
    (h : Supplements.IsSmoothRegularNeighbourhood 3 X N)
    (h' : Supplements.IsSmoothRegularNeighbourhood 3 X N')
    (hg : IsSmoothHandlebody g (closure Nᶜ)) : IsSmoothHandlebody g (closure N'ᶜ) := by
  obtain ⟨-, ρ, ε, hε, hρ, hρ0, hρX, rfl, hρr⟩ := h
  obtain ⟨-, τ, δ, hδ, hτ, hτ0, hτX, rfl, hτr⟩ := h'
  have h1 : ∀ x, ρ x ∈ Ioc 0 ε → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x ≠ 0 := fun x hx =>
    hρr x hx.2 fun h => hx.1.ne' ((hρX x).2 h)
  have h2 : ∀ x, τ x ∈ Ioc 0 δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x ≠ 0 := fun x hx =>
    hτr x hx.2 fun h => hx.1.ne' ((hτX x).2 h)
  rw [closure_compl_sublevel hρ.continuous fun x hx => h1 x (by rw [hx]; exact ⟨hε, le_rfl⟩)] at hg
  rw [closure_compl_sublevel hτ.continuous fun x hx => h2 x (by rw [hx]; exact ⟨hδ, le_rfl⟩)]
  exact isSmoothHandlebody_superlevel hρ hτ hρ0 hτ0 (fun x => (hρX x).trans (hτX x).symm) hε hδ
    h1 h2 hg

end Checks.Tunnels
