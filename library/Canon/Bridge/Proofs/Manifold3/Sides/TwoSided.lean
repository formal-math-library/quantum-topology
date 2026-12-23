/-
Surfaces with boundary that have sides are two-sided.
-/
import Canon.Bridge.Proofs.Manifold3.Sides.Half
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.FlatSurface
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Two-sidedness of a bordered surface with sides

A compact properly embedded surface that is the zero set of a height with the sign of the last
chart coordinate has an open bicollar.  On either side Brown's collar of the boundary of the side
is sheared near the rim: a collar of the rim in the surface and one in the ambient boundary give
coordinates `z`, the collar of the side gives the depth `d`, and the level `s` is the segment from
`(-s/2, 0)` on the ambient boundary to `(1/2, s/2)` over the surface.

## Main result

* `Canon.SurfaceSide.isTwoSided_of_height`
-/

open Set Topology Filter

noncomputable section

namespace Canon.SurfaceSide

variable {M : Type*} [TopologicalSpace M] {N S : Set M} {f : M → ℝ}

/-- Two points of the shearing segments with the same depth and the same offset agree. -/
theorem segment_injective {u s u' s' : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hu' : 0 ≤ u') (hs' : 0 ≤ s')
    (hd : u * s = u' * s') (hz : u * (1 + s) - s / 2 = u' * (1 + s') - s' / 2) :
    u = u' ∧ s = s' := by
  have h1 : u - u' = (s - s') / 2 := by nlinarith
  have h2 : (s - s') * (s / 2 + u') = 0 := by
    have : u = u' + (s - s') / 2 := by linarith
    rw [this] at hd
    linear_combination hd
  rcases mul_eq_zero.1 h2 with h | h
  · exact ⟨by linarith, by linarith⟩
  · have h3 : s = 0 := by linarith
    have h4 : u' = 0 := by linarith
    subst h3 h4
    exact ⟨by linarith, by linarith⟩

/-- One half of the bicollar, on the closed side `0 ≤ f`. -/
theorem exists_half_bicollar (hM : IsTopologicalManifoldWithBoundary 3 M) (hN : IsOpen N)
    (hS : IsCompact S) (hSN : S ⊆ N) (hP : IsProperlyEmbeddedSurface S)
    (hf : ContinuousOn f N) (hz : ∀ x ∈ N, f x = 0 ↔ x ∈ S)
    (hloc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      s ∈ c.source ∧ c.source ⊆ N ∧ ∀ x ∈ c.source,
        (0 ≤ f x ↔ 0 ≤ (c x).2) ∧ (f x ≤ 0 ↔ (c x).2 ≤ 0)) :
    ∃ Φ : S × Ico (0 : ℝ) 1 → M, Continuous Φ ∧ Function.Injective Φ ∧
      (∀ x, Φ (x, ⟨0, by simp⟩) = x) ∧ (∀ q, Φ q ∈ N ∧ 0 ≤ f (Φ q)) ∧
      (∀ q, Φ q ∈ S → (q.2 : ℝ) = 0) ∧
      ∀ q, (q.1 : M) ∈ manifoldBoundary 3 M → Φ q ∈ manifoldBoundary 3 M := by
  classical
  have := hM.t2Space
  obtain ⟨hX, hXb⟩ := isManifold_side hM hN hf hz hloc
  obtain ⟨hY, hYb⟩ := isManifold_edge hM hN hf hz hloc
  set X : Set M := {x | x ∈ N ∧ 0 ≤ f x}
  set Y : Set M := {x | x ∈ N ∧ 0 ≤ f x ∧ x ∈ manifoldBoundary 3 M}
  set B := manifoldBoundary 2 S
  have hSX : ∀ x : S, (x : M) ∈ X := fun x => ⟨hSN x.2, ((hz _ (hSN x.2)).2 x.2).ge⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have : CompactSpace B := isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  -- the boundary of the rim
  have hBM : ∀ x : S, x ∈ B ↔ (x : M) ∈ manifoldBoundary 3 M := fun x =>
    (hP.isLocallyBicollared.mem_manifoldBoundary_iff hP.isSurface x).symm
  -- the three collars
  obtain ⟨U, c, hU, hCU, hc, hc₀, hcb, -⟩ := hX.exists_collar (C := Subtype.val ⁻¹' S)
    (IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset (by rintro x hx; exact ⟨⟨x, hSX ⟨x, hx⟩⟩, rfl⟩)]))
  obtain ⟨U₁, c₁, -, hCU₁, hc₁, hc₁₀, hc₁b, -⟩ := hP.isSurface.exists_collar isCompact_univ
  obtain ⟨U₂, c₂, -, hCU₂, hc₂, hc₂₀, hc₂b, -⟩ := hY.exists_collar (C := Subtype.val ⁻¹' (S ∩ Y))
    (IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rw [image_preimage_eq_of_subset (by rintro x hx; exact ⟨⟨x, hx.2⟩, rfl⟩)]
      have : S ∩ Y = S ∩ manifoldBoundary 3 M :=
        Subset.antisymm (fun x hx => ⟨hx.1, hx.2.2.2⟩)
          fun x hx => ⟨hx.1, (hSX ⟨x, hx.1⟩).1, (hSX ⟨x, hx.1⟩).2, hx.2⟩
      rw [this]
      exact hS.inter_right isClosed_manifoldBoundary))
  let k₁ : B × Ico (0 : ℝ) 1 → S := fun q => c₁ (⟨q.1, hCU₁ q.1 trivial⟩, q.2)
  have hk₁ : Continuous k₁ := hc₁.continuous.comp (by fun_prop)
  have hk₁i : Function.Injective k₁ := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc₁.injective h)
    exact Prod.ext (congrArg Subtype.val h1) h2
  let β : B → Y := fun b => ⟨(b.1 : M), (hSX b.1).1, (hSX b.1).2, (hBM b.1).1 b.2⟩
  let k₂ : B × Ico (0 : ℝ) 1 → Y := fun q =>
    c₂ (⟨⟨β q.1, (hYb _).2 q.1.1.2⟩, hCU₂ _ ⟨q.1.1.2, (β q.1).2⟩⟩, q.2)
  have hk₂ : Continuous k₂ := hc₂.continuous.comp (by fun_prop)
  have hk₂i : Function.Injective k₂ := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc₂.injective h)
    exact Prod.ext (Subtype.ext (Subtype.ext
      (congrArg (fun z : U₂ => ((z.1.1 : Y) : M)) h1))) h2
  have hk₂0 : ∀ b, (k₂ (b, ⟨0, by simp⟩) : M) = (b.1 : M) := fun b =>
    congrArg (fun z : Y => (z : M)) (hc₂₀ _)
  have hk₁0 : ∀ b, k₁ (b, ⟨0, by simp⟩) = b.1 := fun b => hc₁₀ _
  have hk₂S : ∀ q, (k₂ q : M) ∈ S → (q.2 : ℝ) = 0 := fun q h => hc₂b _ ((hYb _).2 h)
  -- the two rim collars as points of the boundary of the side
  let e₁ : B × Ico (0 : ℝ) 1 → manifoldBoundary 3 X := fun q =>
    ⟨⟨(k₁ q : M), hSX _⟩, (hXb _).2 (Or.inl (k₁ q).2)⟩
  let e₂ : B × Ico (0 : ℝ) 1 → manifoldBoundary 3 X := fun q =>
    ⟨⟨(k₂ q : M), (k₂ q).2.1, (k₂ q).2.2.1⟩, (hXb _).2 (Or.inr (k₂ q).2.2.2)⟩
  have he₁ : Continuous e₁ := by fun_prop
  have he₂ : Continuous e₂ := by fun_prop
  have he₁U : ∀ q, e₁ q ∈ U := fun q => hCU _ (k₁ q).2
  -- how far the collar of the rim in the ambient boundary stays in the collared part
  obtain ⟨σ, hσ0, hσ1, hσU⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      ∀ q : B × Ico (0 : ℝ) 1, (q.2 : ℝ) ≤ σ → e₂ q ∈ U := by
    have hopen : IsOpen (e₂ ⁻¹' U) := hU.preimage he₂
    have hzero : (univ : Set B) ×ˢ {(⟨0, by simp⟩ : Ico (0 : ℝ) 1)} ⊆ e₂ ⁻¹' U := by
      rintro ⟨b, t⟩ ⟨-, ht⟩
      obtain rfl : t = (⟨0, by simp⟩ : Ico (0 : ℝ) 1) := ht
      refine hCU _ ?_
      show (k₂ (b, _) : M) ∈ S
      rw [hk₂0]
      exact b.1.2
    obtain ⟨W, T, -, hT, hW, h0, hWT⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen hzero
    obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 hT _ (h0 rfl)
    refine ⟨min (ε / 2) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun q hq => hWT ⟨hW trivial, hεT ?_⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |(q.2 : ℝ) - 0| < ε
    rw [sub_zero, abs_of_nonneg q.2.2.1]
    linarith [hq.trans (min_le_left _ _)]
  -- the coordinate across the rim in the boundary of the side
  let pr : ℝ → Ico (0 : ℝ) 1 := fun z =>
    ⟨max 0 (min z (1 / 2)), le_max_left _ _,
      (max_le (by norm_num) (min_le_right _ _)).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)⟩
  have hpr : Continuous pr := by fun_prop
  have hprv : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → (pr z : ℝ) = z := fun z h0 h1 => by
    show max 0 (min z (1 / 2)) = z
    rw [min_eq_left h1, max_eq_right h0]
  let pr₂ : ℝ → Ico (0 : ℝ) 1 := fun z =>
    ⟨σ * (pr (-z) : ℝ), mul_nonneg hσ0.le (pr _).2.1,
      (mul_le_of_le_one_right hσ0.le (pr _).2.2.le).trans_lt hσ1⟩
  have hpr₂ : Continuous pr₂ := by fun_prop
  let g : B × ℝ → U := fun q =>
    if h : 0 ≤ q.2 then ⟨e₁ (q.1, pr q.2), he₁U _⟩
      else ⟨e₂ (q.1, pr₂ q.2), hσU _ (mul_le_of_le_one_right hσ0.le (pr _).2.2.le)⟩
  have hg : Continuous g := by
    refine IsEmbedding.subtypeVal.continuous_iff.2 ?_
    have : Subtype.val ∘ g = fun q : B × ℝ =>
        if 0 ≤ q.2 then e₁ (q.1, pr q.2) else e₂ (q.1, pr₂ q.2) := funext fun q => by
      simp only [Function.comp_apply, g]
      split_ifs <;> rfl
    rw [this]
    refine continuous_if_le continuous_const continuous_snd
      (he₁.comp (by fun_prop)).continuousOn (he₂.comp (by fun_prop)).continuousOn fun q hq => ?_
    refine Subtype.ext (Subtype.ext ?_)
    show (k₁ (q.1, pr q.2) : M) = (k₂ (q.1, pr₂ q.2) : M)
    rw [show pr q.2 = ⟨0, by simp⟩ from Subtype.ext (by simp [pr, ← hq]),
      show pr₂ q.2 = ⟨0, by simp⟩ from Subtype.ext (by simp [pr₂, pr, ← hq]), hk₁0, hk₂0]
  have hgS : ∀ q : B × ℝ, (hq : q.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2)) → ((g q).1.1 : M) ∈ S →
      ∃ h : 0 ≤ q.2, ((g q).1.1 : M) = k₁ (q.1, ⟨q.2, h, by linarith [hq.2]⟩) := by
    intro q hq hS'
    by_cases h : 0 ≤ q.2
    · refine ⟨h, ?_⟩
      simp only [g, dif_pos h, e₁]
      rw [show pr q.2 = ⟨q.2, h, by linarith [hq.2]⟩ from Subtype.ext (hprv _ h hq.2)]
    · simp only [g, dif_neg h, e₂] at hS'
      have h0 : σ * (pr (-q.2) : ℝ) = 0 := hk₂S _ hS'
      rw [hprv _ (by linarith) (by linarith [hq.1])] at h0
      rcases mul_eq_zero.1 h0 with h0 | h0 <;> linarith
  have hgi : ∀ p q : B × ℝ, p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) → q.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
      g p = g q → p = q := by
    intro p q hp hq hpq
    have hM' : ((g p).1.1 : M) = ((g q).1.1 : M) := by rw [hpq]
    by_cases hS' : ((g p).1.1 : M) ∈ S
    · obtain ⟨h1, e1⟩ := hgS p hp hS'
      obtain ⟨h2, e2⟩ := hgS q hq (hM' ▸ hS')
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hk₁i (Subtype.ext (e1.symm.trans (hM'.trans e2))))
      exact Prod.ext h3 (congrArg Subtype.val h4)
    · have hneg : ∀ r : B × ℝ, ((g r).1.1 : M) ∉ S → ¬ 0 ≤ r.2 := fun r hr h => hr (by
        simp only [g, dif_pos h, e₁]
        exact (k₁ _).2)
      have hp0 := hneg p hS'
      have hq0 := hneg q (hM' ▸ hS')
      simp only [g, dif_neg hp0, dif_neg hq0, e₂] at hM'
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hk₂i (Subtype.ext hM'))
      have h5 : σ * (pr (-p.2) : ℝ) = σ * (pr (-q.2) : ℝ) := congrArg Subtype.val h4
      rw [hprv _ (by linarith) (by linarith [hp.1]),
        hprv _ (by linarith) (by linarith [hq.1])] at h5
      exact Prod.ext h3 (by linarith [mul_left_cancel₀ hσ0.ne' h5])
  -- the rim band of the surface
  let kI : B × Icc (0 : ℝ) (1 / 2) → S := fun q => k₁ (q.1, ⟨q.2, q.2.2.1, by linarith [q.2.2.2]⟩)
  have hkI : IsClosedEmbedding kI := Continuous.isClosedEmbedding (hk₁.comp (by fun_prop))
    fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hk₁i h)
      exact Prod.ext h1 (Subtype.ext (congrArg (fun z : Ico (0 : ℝ) 1 => (z : ℝ)) h2))
  let K : Set S := range kI
  let L : Set S := (k₁ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ
  have hL : IsClosed L := by
    refine IsOpen.isClosed_compl ?_
    have hU₁ : ∀ z : manifoldBoundary 2 S, z ∈ U₁ := fun z => hCU₁ z trivial
    have hrw : k₁ '' {q | (q.2 : ℝ) < 1 / 2} = c₁ '' {q | (q.2 : ℝ) < 1 / 2} := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1.1, q.2), hq, rfl⟩
    rw [hrw]
    exact hc₁.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hKL : ∀ x, x ∈ K ∨ x ∈ L := fun x => by
    by_cases hx : x ∈ k₁ '' {q | (q.2 : ℝ) < 1 / 2}
    · obtain ⟨q, hq, rfl⟩ := hx
      exact Or.inl ⟨(q.1, ⟨q.2, q.2.2.1, (le_of_lt hq)⟩), rfl⟩
    · exact Or.inr hx
  let kE := hkI.isEmbedding.toHomeomorph
  -- the two formulas
  let inner : (B × Icc (0 : ℝ) (1 / 2)) × Ico (0 : ℝ) 1 → M := fun p =>
    (c (g (p.1.1, (p.1.2 : ℝ) * (1 + p.2) - (p.2 : ℝ) / 2),
      ⟨(p.1.2 : ℝ) * p.2, mul_nonneg p.1.2.2.1 p.2.2.1, by
        nlinarith [p.1.2.2.1, p.1.2.2.2, p.2.2.1, p.2.2.2]⟩) : M)
  let outer : S × Ico (0 : ℝ) 1 → M := fun p =>
    (c (⟨⟨⟨(p.1 : M), hSX _⟩, (hXb _).2 (Or.inl p.1.2)⟩, hCU _ p.1.2⟩,
      ⟨(p.2 : ℝ) / 2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩) : M)
  have hinner : Continuous inner := continuous_subtype_val.comp (hc.continuous.comp
    ((hg.comp (by fun_prop)).prodMk (by fun_prop)))
  have houter : Continuous outer := continuous_subtype_val.comp (hc.continuous.comp (by fun_prop))
  have hband : ∀ p : (B × Icc (0 : ℝ) (1 / 2)) × Ico (0 : ℝ) 1,
      (p.1.2 : ℝ) * (1 + p.2) - (p.2 : ℝ) / 2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun p =>
    ⟨by nlinarith [p.1.2.2.1, p.2.2.1, p.2.2.2], by nlinarith [p.1.2.2.2, p.2.2.1]⟩
  have hagree : ∀ (p : (B × Icc (0 : ℝ) (1 / 2)) × Ico (0 : ℝ) 1), (p.1.2 : ℝ) = 1 / 2 →
      inner p = outer (kI p.1, p.2) := fun p hp => by
    show (c (_, _) : M) = (c (_, _) : M)
    refine congrArg (fun z => (c z : M)) (Prod.ext ?_ (Subtype.ext ?_))
    · have hz : (p.1.2 : ℝ) * (1 + p.2) - (p.2 : ℝ) / 2 = 1 / 2 := by rw [hp]; ring
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      simp only [g, hz, e₁, kI]
      rw [dif_pos (by norm_num)]
      show (k₁ _ : M) = (k₁ _ : M)
      rw [show pr (1 / 2) = ⟨p.1.2, p.1.2.2.1, by linarith [p.1.2.2.2]⟩ from
        Subtype.ext ((hprv _ (by norm_num) le_rfl).trans hp.symm)]
    · show (p.1.2 : ℝ) * p.2 = (p.2 : ℝ) / 2
      rw [hp]
      ring
  let Φ : S × Ico (0 : ℝ) 1 → M := fun q =>
    if h : q.1 ∈ K then inner (kE.symm ⟨q.1, h⟩, q.2) else outer q
  have hkE : ∀ {x : S} (h : x ∈ K), kI (kE.symm ⟨x, h⟩) = x := fun {x} h =>
    congrArg Subtype.val (kE.apply_symm_apply ⟨x, h⟩)
  have hΦK : ∀ q (h : q.1 ∈ K), Φ q = inner (kE.symm ⟨q.1, h⟩, q.2) := fun q h => by simp [Φ, h]
  have hΦL : ∀ q, q.1 ∈ L → Φ q = outer q := fun q hq => by
    by_cases h : q.1 ∈ K
    · have hu : ((kE.symm ⟨q.1, h⟩).2 : ℝ) = 1 / 2 := by
        refine le_antisymm (kE.symm ⟨q.1, h⟩).2.2.2 (le_of_not_gt fun hlt => hq ?_)
        exact ⟨((kE.symm ⟨q.1, h⟩).1, ⟨(kE.symm ⟨q.1, h⟩).2, (kE.symm ⟨q.1, h⟩).2.2.1,
          by linarith⟩), hlt, hkE h⟩
      rw [hΦK q h, hagree (kE.symm ⟨q.1, h⟩, q.2) hu, hkE h]
    · simp [Φ, h]
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← continuousOn_univ]
    have hcover : (univ : Set (S × Ico (0 : ℝ) 1)) =
        (Prod.fst ⁻¹' K) ∪ (Prod.fst ⁻¹' L) := by
      ext q
      exact iff_of_true trivial (hKL q.1)
    rw [hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hkI.isClosed_range.preimage continuous_fst)
      (hL.preimage continuous_fst)
    · refine continuousOn_iff_continuous_domRestrict.2 ?_
      have : Continuous fun q : ↥(Prod.fst ⁻¹' K : Set (S × Ico (0 : ℝ) 1)) =>
          inner (kE.symm ⟨q.1.1, q.2⟩, q.1.2) :=
        hinner.comp ((kE.symm.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
            (continuous_snd.comp continuous_subtype_val))
      exact this.congr fun q => (hΦK q.1 q.2).symm
    · exact houter.continuousOn.congr fun q hq => hΦL q hq
  · intro p q hpq
    have hmix : ∀ (p q : S × Ico (0 : ℝ) 1) (hp : p.1 ∈ K), q.1 ∉ K → Φ p ≠ Φ q := by
      intro p q hp hq he
      rw [hΦK p hp, hΦL q ((hKL q.1).resolve_left hq)] at he
      obtain ⟨h1, -⟩ := Prod.ext_iff.1 (hc.injective (Subtype.ext he))
      have h1' := congrArg (fun z : U => ((z.1.1 : X) : M)) h1
      obtain ⟨h0, h2⟩ := hgS _ (hband (kE.symm ⟨p.1, hp⟩, p.2)) (h1'.symm ▸ q.1.2)
      refine hq ⟨((kE.symm ⟨p.1, hp⟩).1, ⟨_, h0, (hband (kE.symm ⟨p.1, hp⟩, p.2)).2⟩), ?_⟩
      exact Subtype.ext (h2.symm.trans h1')
    by_cases hp : p.1 ∈ K <;> by_cases hq : q.1 ∈ K
    · rw [hΦK p hp, hΦK q hq] at hpq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (Subtype.ext hpq))
      have h3 := hgi _ _ (hband (kE.symm ⟨p.1, hp⟩, p.2)) (hband (kE.symm ⟨q.1, hq⟩, q.2)) h1
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      obtain ⟨h6, h7⟩ := segment_injective (kE.symm ⟨p.1, hp⟩).2.2.1 p.2.2.1
        (kE.symm ⟨q.1, hq⟩).2.2.1 q.2.2.1 (congrArg Subtype.val h2) h5
      refine Prod.ext ?_ (Subtype.ext h7)
      rw [← hkE hp, ← hkE hq]
      exact congrArg kI (Prod.ext h4 (Subtype.ext h6))
    · exact (hmix p q hp hq hpq).elim
    · exact (hmix q p hq hp hpq.symm).elim
    · rw [hΦL p ((hKL _).resolve_left hp), hΦL q ((hKL _).resolve_left hq)] at hpq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (Subtype.ext hpq))
      refine Prod.ext (Subtype.ext (congrArg (fun z : U => ((z.1.1 : X) : M)) h1)) (Subtype.ext ?_)
      have := congrArg Subtype.val h2
      simp only at this
      linarith
  · intro x
    by_cases h : x ∈ K
    · rw [hΦK _ h]
      show (c (_, _) : M) = (x : M)
      rw [show (⟨((kE.symm ⟨x, h⟩).2 : ℝ) * 0, by simp, by simp⟩ : Ico (0 : ℝ) 1) = ⟨0, by simp⟩
        from Subtype.ext (mul_zero _), hc₀]
      simp only [zero_div, add_zero, mul_one, sub_zero, g, dif_pos (kE.symm ⟨x, h⟩).2.2.1, e₁]
      have := congrArg Subtype.val (hkE h)
      rw [← this]
      show (k₁ _ : M) = (k₁ _ : M)
      rw [show pr ((kE.symm ⟨x, h⟩).2 : ℝ) = ⟨_, (kE.symm ⟨x, h⟩).2.2.1, by
        linarith [(kE.symm ⟨x, h⟩).2.2.2]⟩ from
          Subtype.ext (hprv _ (kE.symm ⟨x, h⟩).2.2.1 (kE.symm ⟨x, h⟩).2.2.2)]
    · rw [hΦL _ ((hKL _).resolve_left h)]
      show (c (_, _) : M) = (x : M)
      rw [show (⟨(0 : ℝ) / 2, by simp, by simp⟩ : Ico (0 : ℝ) 1) = ⟨0, by simp⟩
        from Subtype.ext (zero_div _), hc₀]
  · intro q
    by_cases h : q.1 ∈ K
    · rw [hΦK _ h]; exact (c _).2
    · rw [hΦL _ ((hKL _).resolve_left h)]; exact (c _).2
  · intro q hq
    by_cases h : q.1 ∈ K
    · rw [hΦK _ h] at hq
      have hd : ((kE.symm ⟨q.1, h⟩).2 : ℝ) * q.2 = 0 := hcb _ ((hXb _).2 (Or.inl hq))
      rcases mul_eq_zero.1 hd with hu | hs
      · have hq' : (c (g ((kE.symm ⟨q.1, h⟩).1,
            ((kE.symm ⟨q.1, h⟩).2 : ℝ) * (1 + q.2) - (q.2 : ℝ) / 2), ⟨0, by simp⟩) : M) ∈ S := by
          convert hq using 5
          exact Subtype.ext hd.symm
        rw [hc₀] at hq'
        obtain ⟨h0, -⟩ := hgS _ (hband (kE.symm ⟨q.1, h⟩, q.2)) hq'
        simp only [hu, zero_mul] at h0
        linarith [q.2.2.1]
      · exact hs
    · rw [hΦL _ ((hKL _).resolve_left h)] at hq
      have hd : (q.2 : ℝ) / 2 = 0 := hcb _ ((hXb _).2 (Or.inl hq))
      linarith
  · intro q hq
    have hqK : q.1 ∈ K := ⟨(⟨q.1, (hBM _).2 hq⟩, ⟨0, by norm_num, by norm_num⟩), hk₁0 _⟩
    have he : kE.symm ⟨q.1, hqK⟩ = (⟨q.1, (hBM _).2 hq⟩, ⟨0, by norm_num, by norm_num⟩) :=
      hkI.injective ((hkE hqK).trans (hk₁0 ⟨q.1, (hBM _).2 hq⟩).symm)
    rw [hΦK _ hqK, he]
    show (c (_, _) : M) ∈ _
    rw [show (⟨(0 : ℝ) * q.2, by simp, by simp⟩ : Ico (0 : ℝ) 1) = ⟨0, by simp⟩
      from Subtype.ext (zero_mul _), hc₀]
    simp only [zero_mul, g]
    split_ifs with h0
    · have hs : (q.2 : ℝ) = 0 := by linarith [q.2.2.1]
      show (k₁ _ : M) ∈ _
      rw [show pr (0 - (q.2 : ℝ) / 2) = ⟨0, by simp⟩ from Subtype.ext (by simp [pr, hs]), hk₁0]
      exact hq
    · exact (k₂ _).2.2.2

/-- **A surface with sides is two-sided.**  A compact properly embedded surface in a 3-manifold
with boundary that is the zero set of a height, which in charts `H² × ℝ` has the sign of the last
coordinate, has an open bicollar. -/
theorem isTwoSided_of_height (hM : IsTopologicalManifoldWithBoundary 3 M) (hN : IsOpen N)
    (hS : IsCompact S) (hSN : S ⊆ N) (hP : IsProperlyEmbeddedSurface S)
    (hf : ContinuousOn f N) (hz : ∀ x ∈ N, f x = 0 ↔ x ∈ S)
    (hloc : ∀ s ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      s ∈ c.source ∧ c.source ⊆ N ∧ ∀ x ∈ c.source,
        (0 ≤ f x ↔ 0 ≤ (c x).2) ∧ (f x ≤ 0 ↔ (c x).2 ≤ 0)) :
    IsTwoSided S := by
  classical
  obtain ⟨a, ha, hai, ha₀, haf, haS, hab⟩ := exists_half_bicollar hM hN hS hSN hP hf hz hloc
  obtain ⟨b, hb, hbi, hb₀, hbf, hbS, hbb⟩ := exists_half_bicollar (f := fun x => -f x) hM hN hS hSN
    hP hf.neg (fun x hx => neg_eq_zero.trans (hz x hx)) fun s hs => by
      obtain ⟨c, hsc, hcN, hc⟩ := hloc s hs
      refine ⟨c.transHomeomorph ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)), hsc, hcN,
        fun x hx => ?_⟩
      simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
        Homeomorph.coe_prodCongr, Prod.map_snd, Homeomorph.coe_neg]
      constructor
      · rw [neg_nonneg, neg_nonneg]; exact (hc x hx).2
      · rw [neg_nonpos, neg_nonpos]; exact (hc x hx).1
  let top : S × Ioo (-1 : ℝ) 1 → S × Ico (0 : ℝ) 1 := fun q =>
    (q.1, ⟨max (q.2 : ℝ) 0, le_max_right _ _, max_lt q.2.2.2 one_pos⟩)
  let bot : S × Ioo (-1 : ℝ) 1 → S × Ico (0 : ℝ) 1 := fun q =>
    (q.1, ⟨max (-(q.2 : ℝ)) 0, le_max_right _ _, max_lt (by linarith [q.2.2.1]) one_pos⟩)
  let d : S × Ioo (-1 : ℝ) 1 → M := fun q => if 0 ≤ (q.2 : ℝ) then a (top q) else b (bot q)
  have hd₀ : ∀ q : S × Ioo (-1 : ℝ) 1, (q.2 : ℝ) = 0 → a (top q) = q.1 ∧ b (bot q) = q.1 :=
    fun q h => by
      simp [top, bot, h]
      exact ⟨ha₀ q.1, hb₀ q.1⟩
  have hd : Continuous d := by
    refine continuous_if_le continuous_const (by fun_prop)
      (ha.comp (by fun_prop)).continuousOn (hb.comp (by fun_prop)).continuousOn fun q hq => ?_
    exact (hd₀ q hq.symm).1.trans (hd₀ q hq.symm).2.symm
  have hmix : ∀ p q : S × Ioo (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) → ¬ 0 ≤ (q.2 : ℝ) →
      a (top p) ≠ b (bot q) := fun p q hp hq h => by
    have h0 : f (a (top p)) = 0 :=
      le_antisymm (by rw [h]; linarith [(hbf (bot q)).2]) (haf _).2
    have := hbS (bot q) (h ▸ (hz _ (haf _).1).1 h0)
    simp [bot] at this
    linarith
  have hinj : Function.Injective d := fun p q h => by
    simp only [d] at h
    split_ifs at h with hp hq
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hai h)
      simp [top, hp, hq] at h2
      exact Prod.ext h1 (Subtype.ext h2)
    · exact (hmix p q hp hq h).elim
    · exact (hmix q p ‹_› hp h.symm).elim
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbi h)
      simp [bot, le_of_lt (not_le.1 hp), le_of_lt (not_le.1 ‹¬ 0 ≤ (q.2 : ℝ)›)] at h2
      exact Prod.ext h1 (Subtype.ext h2)
  let φ : S × ℝ ≃ₜ S × Ioo (-1 : ℝ) 1 :=
    (Homeomorph.refl S).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hopen : IsOpenMap (d ∘ φ) := by
    refine isOpenMap_of_injective_boundary (X := S × ℝ) hP.isSurface.prod_real hM
      (hd.comp φ.continuous) (hinj.comp φ.injective) fun p hp => ?_
    have hp' : ((φ p).1 : M) ∈ manifoldBoundary 3 M :=
      (hP.isLocallyBicollared.mem_manifoldBoundary_iff hP.isSurface _).2
        (hP.isSurface.mem_manifoldBoundary_prod_real_iff.1 hp)
    simp only [Function.comp_apply, d]
    split_ifs
    · exact hab (top _) hp'
    · exact hbb (bot _) hp'
  have hopen' : IsOpenMap d := by
    have := hopen.comp φ.symm.isOpenMap
    simpa [Function.comp_def] using this
  refine ⟨d, .of_continuous_injective_isOpenMap hd hinj hopen', fun x => ?_⟩
  simp only [d, le_refl, ↓reduceIte]
  exact (hd₀ (x, ⟨0, by simp⟩) rfl).1

end Canon.SurfaceSide
