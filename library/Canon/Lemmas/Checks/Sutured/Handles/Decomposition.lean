/-
A balanced diagram defines its sutured manifold: a product with two-handles.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Attached
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Sides
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap

/-!
# The manifold of a balanced diagram

A balanced diagram is given by a field and a height on the sutured manifold.  Here the manifold is
found again from the surface and its circles: it is the product of the surface and the interval
`[-1, 1]` with two-handles attached along the lower circles at the bottom and along the upper
circles at the top, and the annuli are the product of the boundary of the surface and the interval.

## Main definitions and results

* `Checks.Handles.IsHandleSum D Φ lo up`: the maps are such a product and such handles.
* `Checks.Handles.exists_twoHandles`: they exist for every balanced diagram.
-/

open Set Filter Function Manifold Metric Topology
open scoped ContDiff

noncomputable section

namespace Checks.Handles

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Running into a point backwards. -/
theorem runsInto_neg_iff {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {x p : M} :
    RunsInto (fun q => -u q) x p ↔
      ∃ c : ℝ → M, IsMIntegralCurveOn c u (Iic 0) ∧ c 0 = x ∧ Tendsto c atBot (𝓝 p) := by
  have key : ∀ {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {c : ℝ → M} {s t : Set ℝ},
      IsMIntegralCurveOn c (fun q => -w q) s → (∀ r ∈ t, -r ∈ s) →
        IsMIntegralCurveOn (fun r => c (-r)) w t := fun {w c s t} hc hst => by
    have h1 : IsMIntegralCurveOn (c ∘ fun r => r * (-1)) w {r | r * (-1) ∈ s} := by
      simpa [Pi.smul_def, Pi.neg_def] using hc.comp_mul (-1)
    simp only [comp_def, mul_neg, mul_one] at h1
    exact h1.mono hst
  constructor
  · rintro ⟨c, hc, rfl, hlim⟩
    exact ⟨fun r => c (-r), key hc fun r hr => mem_Ici.2 (neg_nonneg.2 hr), by simp,
      hlim.comp tendsto_neg_atBot_atTop⟩
  · rintro ⟨c, hc, rfl, hlim⟩
    exact ⟨fun r => c (-r), key (w := fun q => -u q) (by simpa using hc)
      fun r hr => mem_Iic.2 (neg_nonpos.2 hr), by simp, hlim.comp tendsto_neg_atTop_atBot⟩

variable [CompactSpace M] [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- A point between the extreme levels that runs into a saddle is in the interior. -/
theorem IsSide.mem_interior_of_runsInto {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {d : ℕ}
    {b : Fin d → M} (h : IsSide u g b) {x : M} {j : Fin d} (hx : |g x| < 1)
    (hr : RunsInto u x (b j)) : x ∈ (𝓡∂ 3).interior M := by
  obtain ⟨c, hc, rfl, hlim⟩ := hr
  have hopen : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (hopen.eventually_mem (h.mem_interior (b j)
    ((h.zero_iff _ (h.pos j).le).2 ⟨j, rfl⟩)))).and (eventually_ge_atTop 0)).exists
  exact (h.interior_iff _ _ _ (CurveReaches.of_curve hc ordConnected_Ici self_mem_Ici
    (mem_Ici.2 ht0)) hx (h.abs_lt _ ht)).2 ht

variable {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}

/-- The closed surface of a balanced diagram is the level zero. -/
theorem mem_closure_range_inclusion (D : BalancedDiagram γ) {x : M} :
    x ∈ closure (range D.inclusion) ↔ D.height x = 0 := by
  refine ⟨fun hx => ?_, fun h0 => ?_⟩
  · exact closure_minimal (t := {q | D.height q = 0}) (D.range_inclusion.le.trans fun q hq => hq.2)
      (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hx
  by_cases hx : x ∈ (𝓡∂ 3).interior M
  · exact subset_closure (D.range_inclusion.ge ⟨hx, h0⟩)
  · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hx
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨U, -, -, hUN, -, K, -, hKU, -, -, -, y, hy, -⟩ := D.exists_slit_surface hx h0 hN
    exact ⟨y, hUN (hKU hy), hy.2⟩

/-- The sutures are the boundary of the level zero. -/
theorem mem_sutures_iff (D : BalancedDiagram γ) {x : M} :
    x ∈ ⋃ i, range (γ.suture i) ↔ x ∈ (𝓡∂ 3).boundary M ∧ D.height x = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
    exact ⟨γ.collar_subset i ⟨(z, 0), rfl⟩, D.isGradientLike.2.2.2.2.2.2.1.2.2.2 i z⟩
  · obtain ⟨i, z, rfl⟩ := D.exists_eq_suture_of_height_eq_zero h.1 h.2
    exact mem_iUnion.2 ⟨i, z, rfl⟩

section Sides

variable {D : BalancedDiagram γ} {c₁ c₂ h₁ h₂ : Fin D.size → Plane × ℝ → M} {r₁ r₂ : ℝ}
  {τ₁ τ₂ : M → ℝ} {G₁ G₂ : M × ℝ → M} {Φ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M}

/-- The map `Φ` is the product of the closed surface of the diagram and the interval `[-1, 1]`,
made of the product `G₁` above and the product `G₂` below the surface. -/
structure IsJoined (D : BalancedDiagram γ) (G₁ G₂ : M × ℝ → M)
    (Φ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M) : Prop where
  isClosedEmbedding : IsClosedEmbedding Φ
  upper : ∀ p, 0 ≤ (p.2 : ℝ) → Φ p = G₁ (p.1, p.2)
  lower : ∀ p, (p.2 : ℝ) ≤ 0 → Φ p = G₂ (p.1, -p.2)

theorem mem_upper (x : closure (range D.inclusion)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((x : M), s) ∈ {x | D.height x = 0} ×ˢ Icc (0 : ℝ) 1 :=
  ⟨(mem_closure_range_inclusion D).1 x.2, hs⟩

theorem mem_lower (x : closure (range D.inclusion)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((x : M), s) ∈ {x | -D.height x = 0} ×ˢ Icc (0 : ℝ) 1 :=
  ⟨neg_eq_zero.2 ((mem_closure_range_inclusion D).1 x.2), hs⟩

variable (hs₁ : IsSide D.field D.height D.upperZero)
  (hs₂ : IsSide (fun q => -D.field q) (fun q => -D.height q) D.lowerZero)
  (hH₁ : IsHandles D.field D.height D.upperZero c₁ r₁ τ₁ h₁)
  (hH₂ : IsHandles (fun q => -D.field q) (fun q => -D.height q) D.lowerZero c₂ r₂ τ₂ h₂)
  (hG₁ : IsSideProduct D.field D.height h₁ G₁)
  (hG₂ : IsSideProduct (fun q => -D.field q) (fun q => -D.height q) h₂ G₂)

include hG₁ hG₂

/-- The two sides fit together. -/
theorem exists_isJoined : ∃ Φ, IsJoined D G₁ G₂ Φ := by
  let Φ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M := fun p =>
    if 0 ≤ (p.2 : ℝ) then G₁ (p.1, max 0 p.2) else G₂ (p.1, max 0 (-p.2))
  have h0 : ∀ x : closure (range D.inclusion), D.height x = 0 := fun x =>
    (mem_closure_range_inclusion D).1 x.2
  have hcont : Continuous Φ := by
    refine Continuous.if_le (hG₁.continuousOn.comp_continuous (by fun_prop) fun p =>
        mem_upper p.1 ⟨le_max_left _ _, max_le zero_le_one p.2.2.2⟩)
      (hG₂.continuousOn.comp_continuous (by fun_prop) fun p =>
        mem_lower p.1 ⟨le_max_left _ _, max_le zero_le_one (by linarith [p.2.2.1])⟩)
      continuous_const (by fun_prop) fun p hp => ?_
    rw [← hp, neg_zero, max_self, hG₁.start _ (h0 _), hG₂.start _ (neg_eq_zero.2 (h0 _))]
  have e₁ : ∀ p, 0 ≤ (p.2 : ℝ) → Φ p = G₁ (p.1, p.2) := fun p hp => by
    simp only [Φ, if_pos hp, max_eq_right hp]
  have e₂ : ∀ p, (p.2 : ℝ) ≤ 0 → Φ p = G₂ (p.1, -p.2) := fun p hp => by
    rcases hp.eq_or_lt with h | h
    · rw [e₁ p h.ge, h, neg_zero, hG₁.start _ (h0 _), hG₂.start _ (neg_eq_zero.2 (h0 _))]
    · simp only [Φ, if_neg (not_le.2 h), max_eq_right (neg_nonneg.2 hp)]
  have m₁ : ∀ p : closure (range D.inclusion) × Icc (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) →
      ((p.1 : M), (p.2 : ℝ)) ∈ {x | D.height x = 0} ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
    mem_upper p.1 ⟨hp, p.2.2.2⟩
  have m₂ : ∀ p : closure (range D.inclusion) × Icc (-1 : ℝ) 1, (p.2 : ℝ) ≤ 0 →
      ((p.1 : M), -(p.2 : ℝ)) ∈ {x | -D.height x = 0} ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
    mem_lower p.1 ⟨neg_nonneg.2 hp, by linarith [p.2.2.1]⟩
  have l₁ : ∀ p, 0 ≤ (p.2 : ℝ) → 0 ≤ D.height (Φ p) := fun p hp => by
    rw [e₁ p hp]
    exact (hG₁.image_eq.le ⟨_, m₁ p hp, rfl⟩).1
  have l₂ : ∀ p, (p.2 : ℝ) ≤ 0 → D.height (Φ p) ≤ 0 := fun p hp => by
    rw [e₂ p hp]
    exact neg_nonneg.1 (hG₂.image_eq.le ⟨_, m₂ p hp, rfl⟩).1
  have hzero : ∀ p, D.height (Φ p) = 0 → (p.2 : ℝ) = 0 := fun p hp0 => by
    rcases le_total 0 (p.2 : ℝ) with hp | hp
    · rw [e₁ p hp] at hp0
      exact hG₁.eq_zero_of_level (m₁ p hp).1 (m₁ p hp).2 hp0
    · rw [e₂ p hp, ← neg_eq_zero] at hp0
      exact neg_eq_zero.1 (hG₂.eq_zero_of_level (m₂ p hp).1 (m₂ p hp).2 hp0)
  have hinj : Injective Φ := fun p q he => by
    have hpq : (0 ≤ (p.2 : ℝ) ∧ 0 ≤ (q.2 : ℝ)) ∨ ((p.2 : ℝ) ≤ 0 ∧ (q.2 : ℝ) ≤ 0) := by
      rcases le_total 0 (p.2 : ℝ) with hp | hp <;> rcases le_total 0 (q.2 : ℝ) with hq | hq
      · exact Or.inl ⟨hp, hq⟩
      · exact Or.inr ⟨(hzero p ((he ▸ l₂ q hq).antisymm (l₁ p hp))).le, hq⟩
      · exact Or.inr ⟨hp, (hzero q ((he ▸ l₂ p hp).antisymm (l₁ q hq))).le⟩
      · exact Or.inr ⟨hp, hq⟩
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [e₁ p hp, e₁ q hq] at he
      have h1 := Prod.mk.inj (hG₁.injOn (m₁ p hp) (m₁ q hq) he)
      exact Prod.ext (Subtype.ext h1.1) (Subtype.ext h1.2)
    · rw [e₂ p hp, e₂ q hq] at he
      have h1 := Prod.mk.inj (hG₂.injOn (m₂ p hp) (m₂ q hq) he)
      exact Prod.ext (Subtype.ext h1.1) (Subtype.ext (neg_injective h1.2))
  have : CompactSpace (closure (range D.inclusion)) :=
    isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  exact ⟨Φ, hcont.isClosedEmbedding hinj, e₁, e₂⟩

namespace IsJoined

variable (hΦ : IsJoined D G₁ G₂ Φ)

include hΦ

omit hG₂ in
theorem height_nonneg {p : closure (range D.inclusion) × Icc (-1 : ℝ) 1} (hp : 0 ≤ (p.2 : ℝ)) :
    0 ≤ D.height (Φ p) := by
  rw [hΦ.upper p hp]
  exact (hG₁.image_eq.le ⟨_, mem_upper p.1 ⟨hp, p.2.2.2⟩, rfl⟩).1

omit hG₁ in
theorem height_nonpos {p : closure (range D.inclusion) × Icc (-1 : ℝ) 1} (hp : (p.2 : ℝ) ≤ 0) :
    D.height (Φ p) ≤ 0 := by
  rw [hΦ.lower p hp]
  exact neg_nonneg.1 (hG₂.image_eq.le
    ⟨_, mem_lower p.1 ⟨neg_nonneg.2 hp, by linarith [p.2.2.1]⟩, rfl⟩).1

omit hG₁ hG₂ in
theorem upper_subset : G₁ '' ({x | D.height x = 0} ×ˢ Icc 0 1) ⊆ range Φ := by
  rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
  exact ⟨(⟨x, (mem_closure_range_inclusion D).2 hx⟩, ⟨s, by linarith [hs.1], hs.2⟩),
    hΦ.upper _ hs.1⟩

omit hG₁ hG₂ in
theorem lower_subset : G₂ '' ({x | -D.height x = 0} ×ˢ Icc 0 1) ⊆ range Φ := by
  rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
  refine ⟨(⟨x, (mem_closure_range_inclusion D).2 (neg_eq_zero.1 hx)⟩,
    ⟨-s, by linarith [hs.2], by linarith [hs.1]⟩), ?_⟩
  rw [hΦ.lower _ (neg_nonpos.2 hs.1), neg_neg]

include hs₁ hH₁ in
/-- The handles above the surface. -/
theorem areTwoHandles_upper : AreTwoHandles Φ ⟨1, by norm_num⟩
    (fun j => D.inclusion '' range (D.upper j)) γ.rPlus fun j p => h₁ j (p.1, p.2) := by
  refine (hG₁.areTwoHandles hs₁ hH₁ (fun x => mem_closure_range_inclusion D)
    (fun x => hΦ.upper _ zero_le_one) fun y hy => ⟨?_, fun h => hΦ.upper_subset h⟩).congr
    (fun j x hx => ?_) ?_
  · rintro ⟨p, rfl⟩
    have hp : 0 ≤ (p.2 : ℝ) := le_of_not_ge fun hp => (hΦ.height_nonpos hG₂ hp).not_gt hy
    exact ⟨_, mem_upper p.1 ⟨hp, p.2.2.2⟩, (hΦ.upper p hp).symm⟩
  · have hx0 := (mem_closure_range_inclusion D).1 hx
    rw [D.range_upper]
    exact ⟨fun h => h.2, fun h => ⟨D.range_inclusion.ge ⟨hs₁.mem_interior_of_runsInto
      (by simp [hx0]) h, hx0⟩, h⟩⟩
  · ext y
    refine ⟨fun hy => D.isGradientLike.2.2.2.2.2.2.1.2.2.1 y hy, fun hy => ?_⟩
    have hy : D.height y = 1 := hy
    rcases D.mem_rMinus_or_rPlus (q := y) (by rw [hy, abs_one]) with h | h
    · linarith [h.2]
    · exact h.1

include hs₂ hH₂ in
/-- The handles below the surface. -/
theorem areTwoHandles_lower : AreTwoHandles Φ ⟨-1, by norm_num⟩
    (fun i => D.inclusion '' range (D.lower i)) γ.rMinus fun i p => h₂ i (p.1, p.2) := by
  refine (hG₂.areTwoHandles hs₂ hH₂ (fun x => (mem_closure_range_inclusion D).trans
    neg_eq_zero.symm) (fun x => by rw [hΦ.lower _ (by norm_num), neg_neg]) fun y hy =>
      ⟨?_, fun h => hΦ.lower_subset h⟩).congr (fun i x hx => ?_) ?_
  · rintro ⟨p, rfl⟩
    have hp : (p.2 : ℝ) ≤ 0 :=
      le_of_not_ge fun hp => (hΦ.height_nonneg hG₁ hp).not_gt (neg_pos.1 hy)
    exact ⟨_, mem_lower p.1 ⟨neg_nonneg.2 hp, by linarith [p.2.2.1]⟩, (hΦ.lower p hp).symm⟩
  · have hx0 := (mem_closure_range_inclusion D).1 hx
    rw [D.range_lower]
    exact ⟨fun h => runsInto_neg_iff.2 h.2, fun h => ⟨D.range_inclusion.ge
      ⟨hs₂.mem_interior_of_runsInto (by simp [hx0]) h, hx0⟩, runsInto_neg_iff.1 h⟩⟩
  · ext y
    refine ⟨fun hy => neg_eq_iff_eq_neg.2 (D.isGradientLike.2.2.2.2.2.2.1.2.1 y hy), fun hy => ?_⟩
    have hy : D.height y = -1 := neg_eq_iff_eq_neg.1 hy
    rcases D.mem_rMinus_or_rPlus (q := y) (by rw [hy, abs_neg, abs_one]) with h | h
    · exact h.1
    · linarith [h.2]

include hs₁ hs₂ hH₁ hH₂ in
/-- The annuli are the product of the sutures and the interval. -/
theorem image_sutures : Φ '' {p | (p.1 : M) ∈ ⋃ i, range (γ.suture i)} = γ.annuli := by
  have hlim := D.isGradientLike.2.2.2.2.2.2.1
  have hF : ∀ y ∈ (𝓡∂ 3).boundary M, |D.height y| < 1 → y ∈ γ.annuli := fun y hy h1 => by
    obtain ⟨i, z, t, ht, rfl⟩ :=
      D.isGradientLike.mem_annulus_of_boundary D.tori_eq_empty hy h1.ne
    exact mem_iUnion.2 ⟨i, (z, t), Ioo_subset_Icc_self ht, rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hpb, hp0⟩ := (mem_sutures_iff D).1 hp
    rcases le_total 0 (p.2 : ℝ) with h | h
    · rw [hΦ.upper p h]
      exact hG₁.mem_of_boundary hs₁ hH₁ GoodSurface.isClosed_annuli hF hp0 hpb ⟨h, p.2.2.2⟩
    · rw [hΦ.lower p h]
      exact hG₂.mem_of_boundary hs₂ hH₂ GoodSurface.isClosed_annuli (by simpa using hF)
        (neg_eq_zero.2 hp0) hpb ⟨neg_nonneg.2 h, by linarith [p.2.2.1]⟩
  · have hcl : IsClosed (Φ '' {p | (p.1 : M) ∈ ⋃ i, range (γ.suture i)}) := by
      refine hΦ.isClosedEmbedding.isClosedMap _ (IsClosed.preimage
        (continuous_subtype_val.comp continuous_fst)
        (isClosed_iUnion_of_finite fun i => (isCompact_range ?_).isClosed))
      exact (γ.collar i).contMDiff.continuous.comp (by fun_prop : Continuous fun z => (z, (0 : ℝ)))
    intro y hy
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hy
    have hmaps : MapsTo (fun t => γ.collar i (z, t)) (Ioo (-1 : ℝ) 1)
        (Φ '' {p | (p.1 : M) ∈ ⋃ i, range (γ.suture i)}) := fun t ht => by
      have hb : γ.collar i (z, t) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i ⟨_, rfl⟩
      have h1 : |D.height (γ.collar i (z, t))| < 1 :=
        (abs_le.2 (hlim.1 _)).lt_of_ne fun h1 => by
          rcases D.mem_rMinus_or_rPlus h1 with h | h
          · exact ((γ.mem_rMinus_iff i (z, t)).1 h.1).not_gt ht.1
          · exact ((γ.mem_rPlus_iff i (z, t)).1 h.1).not_gt ht.2
      rcases le_total 0 (D.height (γ.collar i (z, t))) with h | h
      · obtain ⟨x, s, hx, hxb, hs, he⟩ := (hG₁.boundary_iff hs₁ hH₁).1 ⟨hb, h, (abs_lt.1 h1).2⟩
        exact ⟨(⟨x, (mem_closure_range_inclusion D).2 hx⟩, ⟨s, by linarith [hs.1], hs.2.le⟩),
          (mem_sutures_iff D).2 ⟨hxb, hx⟩, (hΦ.upper _ hs.1).trans he⟩
      · obtain ⟨x, s, hx, hxb, hs, he⟩ := (hG₂.boundary_iff hs₂ hH₂).1
          ⟨hb, neg_nonneg.2 h, by linarith [(abs_lt.1 h1).1]⟩
        refine ⟨(⟨x, (mem_closure_range_inclusion D).2 (neg_eq_zero.1 hx)⟩,
          ⟨-s, by linarith [hs.2], by linarith [hs.1]⟩),
          (mem_sutures_iff D).2 ⟨hxb, neg_eq_zero.1 hx⟩, ?_⟩
        rw [hΦ.lower _ (neg_nonpos.2 hs.1), neg_neg]
        exact he
    have h2 := hmaps.closure_of_continuousOn
      ((γ.collar i).contMDiff.continuous.comp (by fun_prop)).continuousOn
    rw [closure_Ioo (by norm_num), hcl.closure_eq] at h2
    exact h2 ht

/-- The vertical lines lie on the trajectories. -/
theorem exists_curveReaches (p : closure (range D.inclusion) × Icc (-1 : ℝ) 1) :
    ∃ t, CurveReaches D.field p.1 t (Φ p) := by
  rcases le_total 0 (p.2 : ℝ) with h | h
  · obtain ⟨t, -, ht⟩ := hG₁.reaches p.1 p.2 ((mem_closure_range_inclusion D).1 p.1.2) ⟨h, p.2.2.2⟩
    exact ⟨t, hΦ.upper p h ▸ ht⟩
  · obtain ⟨t, -, ht⟩ := hG₂.reaches p.1 (-p.2) (neg_eq_zero.2 ((mem_closure_range_inclusion D).1
      p.1.2)) ⟨neg_nonneg.2 h, by linarith [p.2.2.1]⟩
    exact ⟨-t, hΦ.lower p h ▸ curveReaches_neg_iff.1 (by rwa [neg_neg])⟩

end IsJoined

end Sides

/-- The map `Φ` is a product of the closed surface of the balanced diagram and the interval
`[-1, 1]`, in which the surface is the middle and the vertical lines go up along the trajectories,
and the manifold is this product with disjoint two-handles attached in the interior of the surface,
along the lower circles at the bottom and along the upper circles at the top.  After this the bottom
is `R₋` and the top is `R₊`, and the annuli are the product of the sutures and the interval. -/
structure IsHandleSum (D : BalancedDiagram γ) (Φ : closure (range D.inclusion) × Icc (-1 : ℝ) 1 → M)
    (lo up : Fin D.size → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M) : Prop where
  isClosedEmbedding : IsClosedEmbedding Φ
  middle : ∀ x, Φ (x, ⟨0, by norm_num⟩) = x
  height_nonneg : ∀ p, 0 ≤ (p.2 : ℝ) → 0 ≤ D.height (Φ p)
  reaches : ∀ p, ∃ t, CurveReaches D.field p.1 t (Φ p)
  areTwoHandles_lower : AreTwoHandles Φ ⟨-1, by norm_num⟩
    (fun i => D.inclusion '' range (D.lower i)) γ.rMinus lo
  areTwoHandles_upper : AreTwoHandles Φ ⟨1, by norm_num⟩
    (fun j => D.inclusion '' range (D.upper j)) γ.rPlus up
  mem_interior_lower : ∀ i p x, Φ (x, ⟨-1, by norm_num⟩) = lo i p → (x : M) ∈ (𝓡∂ 3).interior M
  mem_interior_upper : ∀ j p x, Φ (x, ⟨1, by norm_num⟩) = up j p → (x : M) ∈ (𝓡∂ 3).interior M
  disjoint : ∀ i j, Disjoint (range (lo i)) (range (up j))
  union : (range Φ ∪ (⋃ i, range (lo i)) ∪ ⋃ j, range (up j)) = univ
  image_sutures : Φ '' {p | (p.1 : M) ∈ ⋃ i, range (γ.suture i)} = γ.annuli

/-- **A balanced diagram defines its sutured manifold**: the manifold is the product of the closed
surface and an interval with two-handles attached along the circles. -/
theorem exists_twoHandles (D : BalancedDiagram γ) : ∃ Φ lo up, IsHandleSum D Φ lo up := by
  have hs₁ := isSide_upper D
  have hs₂ := isSide_lower D
  obtain ⟨c₁, r₁, τ₁, ht₁⟩ := hs₁.exists_tubes
  obtain ⟨c₂, r₂, τ₂, ht₂⟩ := hs₂.exists_tubes
  obtain ⟨h₁, hH₁⟩ := ht₁.exists_handles hs₁
  obtain ⟨h₂, hH₂⟩ := ht₂.exists_handles hs₂
  obtain ⟨G₁, hG₁⟩ := hH₁.exists_product hs₁
  obtain ⟨G₂, hG₂⟩ := hH₂.exists_product hs₂
  obtain ⟨Φ, hΦ⟩ := exists_isJoined hG₁ hG₂
  have h0 : ∀ x : closure (range D.inclusion), D.height x = 0 := fun x =>
    (mem_closure_range_inclusion D).1 x.2
  refine ⟨Φ, fun i p => h₂ i (p.1, p.2), fun j p => h₁ j (p.1, p.2), ?_⟩
  refine
    { isClosedEmbedding := hΦ.isClosedEmbedding
      middle := fun x => by rw [hΦ.upper _ le_rfl, hG₁.start _ (h0 x)]
      height_nonneg := fun p hp => hΦ.height_nonneg hG₁ hp
      reaches := hΦ.exists_curveReaches hG₁ hG₂
      areTwoHandles_lower := hΦ.areTwoHandles_lower hs₂ hH₂ hG₁ hG₂
      areTwoHandles_upper := hΦ.areTwoHandles_upper hs₁ hH₁ hG₁ hG₂
      mem_interior_lower := fun i p x he => ?_
      mem_interior_upper := fun j p x he => ?_
      disjoint := fun i j => ?_
      union := eq_univ_of_forall fun y => ?_
      image_sutures := hΦ.image_sutures hs₁ hs₂ hH₁ hH₂ hG₁ hG₂ }
  · rw [hΦ.lower _ (by norm_num), neg_neg] at he
    exact hG₂.mem_interior_of_handle hs₂ hH₂ (neg_eq_zero.2 (h0 x))
      (j := i) (p := (p.1, p.2)) ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 p.2.2⟩ he
  · rw [hΦ.upper _ zero_le_one] at he
    exact hG₁.mem_interior_of_handle hs₁ hH₁ (h0 x)
      (j := j) (p := (p.1, p.2)) ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 p.2.2⟩ he
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    have h1 := hH₁.handle_pos hs₁ (j := j) (p := (q.1, q.2))
      ⟨mem_closedBall_zero_iff.1 q.1.2, abs_le.2 q.2.2⟩
    have h2 := hH₂.handle_pos hs₂ (j := i) (p := (p.1, p.2))
      ⟨mem_closedBall_zero_iff.1 p.1.2, abs_le.2 p.2.2⟩
    have he : h₁ j (q.1, q.2) = h₂ i (p.1, p.2) := he
    rw [← he] at h2
    linarith
  · rcases le_total 0 (D.height y) with hy | hy
    · rcases hG₁.mem_or_exists hy with h | ⟨j, p, h⟩
      exacts [Or.inl (Or.inl (hΦ.upper_subset h)), Or.inr (mem_iUnion.2 ⟨j, p, h⟩)]
    · rcases hG₂.mem_or_exists (neg_nonneg.2 hy) with h | ⟨i, p, h⟩
      exacts [Or.inl (Or.inl (hΦ.lower_subset h)), Or.inl (Or.inr (mem_iUnion.2 ⟨i, p, h⟩))]

end Checks.Handles

end
