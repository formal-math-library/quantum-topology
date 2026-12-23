import Canon.Bridge.Proofs.Manifold3.BoundaryPush
import Canon.Bridge.Proofs.Manifold3.InnermostDisc
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Manifold3.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion
import Canon.Other.Proofs.Lemmas.Manifold.Torus.TimesInterval
import Canon.Other.Proofs.Manifold.ThreeManifold.Irreducible

/-!
# Discs that cobound a sphere with the boundary are isotopic into it

In an irreducible topological 3-manifold, a two-sided disc whose rim bounds a disc in the boundary
meeting it only there can be moved into the boundary through embedded discs. No compatibility of
the bicollar with a collar of the boundary is needed: the sphere made of a parallel copy of the
disc, a short vertical annulus and a parallel copy of the boundary disc moves in a family, which is
its bicollar.

## Main results

* `Canon.DiscSphere.isIsotopicIntoBoundary`: the isotopy.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

/-- Scaling of the disc by the inverse of the radius `m`, constant on rays outside that radius. -/
def discScale (m : ℝ) (p : planeDisc) : planeDisc :=
  ⟨(max (1 / 2) (max m ‖p.1‖))⁻¹ • p.1, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (le_max_of_le_left (by norm_num)),
      inv_mul_le_iff₀ (lt_max_of_lt_left (by norm_num)), mul_one]
    exact (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The scaling is continuous in the radius and the point. -/
theorem continuous_discScale : Continuous fun q : ℝ × planeDisc => discScale q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  exact (Continuous.inv₀ (by fun_prop)
    fun q => (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 2)).ne').smul (by fun_prop)

/-- Scaling by the radius one is the identity. -/
theorem discScale_one (p : planeDisc) : discScale 1 p = p := by
  refine Subtype.ext ?_
  show (max (1 / 2) (max 1 ‖p.1‖))⁻¹ • p.1 = p.1
  rw [max_eq_left (mem_closedBall_zero_iff.1 p.2), max_eq_right (by norm_num), inv_one, one_smul]

/-- Outside the radius the scaling lands on the rim. -/
theorem norm_discScale {m : ℝ} {p : planeDisc} (h2 : 1 / 2 ≤ ‖p.1‖) (hm : m ≤ ‖p.1‖) :
    ‖(discScale m p).1‖ = 1 := by
  simp only [discScale, max_eq_right hm, max_eq_right h2]
  exact norm_smul_inv_norm (norm_pos_iff.1 (by linarith))

/-- A point is recovered from its scaling and the radius used there. -/
theorem eq_of_discScale_eq {m : ℝ} {p q : planeDisc} (h : discScale m p = discScale m q)
    (hmax : max (1 / 2) (max m ‖p.1‖) = max (1 / 2) (max m ‖q.1‖)) : p = q := by
  have h' : (max (1 / 2) (max m ‖p.1‖))⁻¹ • p.1 = (max (1 / 2) (max m ‖q.1‖))⁻¹ • q.1 :=
    congrArg Subtype.val h
  rw [hmax] at h'
  exact Subtype.ext (smul_right_injective _
    (inv_ne_zero (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 2)).ne') h')

/-- Shrinking a point of the disc by a factor in `[1/2, 1]`. -/
def discShrink (a : ℝ) (p : planeDisc) : planeDisc :=
  ⟨(max (-1) (min a 1)) • p.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
    exact mul_le_one₀ (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)
      (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2)⟩

/-- The norm of a shrunk point. -/
theorem norm_discShrink {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (p : planeDisc) :
    ‖(discShrink a p).1‖ = a * ‖p.1‖ := by
  simp [discShrink, min_eq_left ha', max_eq_right (by linarith : (-1 : ℝ) ≤ a), norm_smul,
    abs_of_nonneg ha]

/-- Scaling undoes shrinking a rim point. -/
theorem discScale_discShrink_of_norm {a m : ℝ} (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hm : m ≤ a)
    {p : planeDisc} (hp : ‖p.1‖ = 1) : discScale m (discShrink a p) = p := by
  refine Subtype.ext ?_
  have hn : ‖(discShrink a p).1‖ = a := by rw [norm_discShrink (by linarith) ha', hp, mul_one]
  show (max (1 / 2) (max m ‖(discShrink a p).1‖))⁻¹ • (discShrink a p).1 = p.1
  rw [hn, max_eq_right hm, max_eq_right ha]
  simp [discShrink, min_eq_left ha', max_eq_right (by linarith : (-1 : ℝ) ≤ a), smul_smul,
    inv_mul_cancel₀ (by linarith : a ≠ 0)]

/-- Scaling by one half undoes halving. -/
theorem discScale_half_discShrink (p : planeDisc) :
    discScale (1 / 2) (discShrink (1 / 2) p) = p := by
  refine Subtype.ext ?_
  have hn : ‖(discShrink (1 / 2) p).1‖ ≤ 1 / 2 := by
    rw [norm_discShrink (by norm_num) (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 p.2]
  show (max (1 / 2) (max (1 / 2) ‖(discShrink (1 / 2) p).1‖))⁻¹ • (discShrink (1 / 2) p).1 = p.1
  rw [max_eq_left hn, max_self]
  show (1 / 2 : ℝ)⁻¹ • ((max (-1) (min (1 / 2) 1)) • p.1) = p.1
  rw [smul_smul, min_eq_left (by norm_num), max_eq_right (by norm_num),
    inv_mul_cancel₀ (by norm_num),
    one_smul]

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The data of a disc `f` onto `S` with a bicollar, and of a disc `g` in the boundary with the
same rim, on whose outside the positive side of the bicollar lies, with a collar. -/
structure DiscSphere (S : Set M) where
  /-- The disc. -/
  f : planeDisc → M
  /-- The disc in the boundary. -/
  g : planeDisc → M
  /-- The bicollar. -/
  c : S × Ioo (-1 : ℝ) 1 → M
  /-- The collar with its pushes. -/
  C : CollarPush 3 M
  isEmbedding_f : IsEmbedding f
  range_f : range f = S
  mem_boundary_f : ∀ p, f p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1
  isEmbedding_g : IsEmbedding g
  range_g : range g ⊆ manifoldBoundary 3 M
  g_rim : ∀ p, ‖p.1‖ = 1 → g p = f p
  isProperlyEmbedded : IsProperlyEmbeddedSurface S
  isOpenEmbedding_c : IsOpenEmbedding c
  c_zero : ∀ x : S, c (x, ⟨0, by simp⟩) = x
  c_notMem : ∀ p : S × Ioo (-1 : ℝ) 1, (p.1 : M) ∈ manifoldBoundary 3 M → 0 < (p.2 : ℝ) →
    c p ∉ range g

namespace DiscSphere

variable (D : DiscSphere S)

/-- The parallel copy of the disc at a level, cut off to half the bicollar. -/
def level (p : planeDisc) (t : ℝ) : M :=
  D.c (⟨D.f p, D.range_f.subset (mem_range_self p)⟩,
    ⟨max (-(1 / 2)) (min t (1 / 2)), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) (min_lt_of_right_lt (by norm_num))⟩)

/-- The parallel copies move continuously. -/
theorem continuous_level : Continuous fun q : planeDisc × ℝ => D.level q.1 q.2 := by
  refine D.isOpenEmbedding_c.continuous.comp (Continuous.prodMk
    ((D.isEmbedding_f.continuous.comp continuous_fst).subtype_mk _) ?_)
  exact (continuous_const.max (continuous_snd.min continuous_const)).subtype_mk _

/-- The parallel copy at level zero is the disc. -/
theorem level_zero (p : planeDisc) : D.level p 0 = D.f p := by
  refine Eq.trans ?_ (D.c_zero ⟨D.f p, D.range_f.subset (mem_range_self p)⟩)
  exact congrArg D.c (Prod.ext rfl (Subtype.ext (by norm_num)))

/-- A point of a parallel copy is in the boundary exactly over the rim. -/
theorem level_mem_boundary_iff (p : planeDisc) (t : ℝ) :
    D.level p t ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1 :=
  (D.isProperlyEmbedded.bicollar_mem_boundary_iff D.isOpenEmbedding_c _).trans
    (D.mem_boundary_f p)

/-- The parallel copies are disjoint and embedded. -/
theorem level_inj {p q : planeDisc} {t t' : ℝ} (ht : -(1 / 2) ≤ t) (ht2 : t ≤ 1 / 2)
    (ht' : -(1 / 2) ≤ t') (ht2' : t' ≤ 1 / 2) (h : D.level p t = D.level q t') :
    p = q ∧ t = t' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (D.isOpenEmbedding_c.injective h)
  refine ⟨D.isEmbedding_f.injective (congrArg Subtype.val h1), ?_⟩
  have h3 := congrArg Subtype.val h2
  dsimp only at h3
  rwa [min_eq_left ht2, max_eq_right ht, min_eq_left ht2', max_eq_right ht'] at h3

/-- Over the rim a positive level is off the disc in the boundary. -/
theorem level_notMem {p : planeDisc} {t : ℝ} (hp : ‖p.1‖ = 1) (ht : 0 < t) :
    D.level p t ∉ range D.g :=
  D.c_notMem _ ((D.mem_boundary_f p).2 hp) (lt_max_of_lt_right (lt_min ht (by norm_num)))

/-- The disc in the boundary, widened by the band over the rim up to the level `τ`. -/
def cap (τ : ℝ) (p : planeDisc) : M :=
  if ‖p.1‖ ≤ 1 / 2 then D.g (discScale (1 / 2) p)
  else D.level (discScale (1 / 2) p) (τ * (2 * ‖p.1‖ - 1))

/-- The widened disc lies in the boundary. -/
theorem cap_mem (τ : ℝ) (p : planeDisc) : D.cap τ p ∈ manifoldBoundary 3 M := by
  unfold cap
  split_ifs with h
  · exact D.range_g (mem_range_self _)
  · exact (D.level_mem_boundary_iff _ _).2
      (norm_discScale (not_le.1 h).le (not_le.1 h).le)

/-- The widened discs move continuously. -/
theorem continuous_cap : Continuous fun q : ℝ × planeDisc => D.cap q.1 q.2 := by
  unfold cap
  refine Continuous.if_le (D.isEmbedding_g.continuous.comp (continuous_discScale.comp
    (continuous_const.prodMk continuous_snd))) (D.continuous_level.comp
      ((continuous_discScale.comp (continuous_const.prodMk continuous_snd)).prodMk (by fun_prop)))
    (by fun_prop) continuous_const fun q hq => ?_
  rw [show q.1 * (2 * ‖q.2.1‖ - 1) = 0 by rw [hq]; ring, D.level_zero]
  exact D.g_rim _ (norm_discScale hq.ge hq.ge)

/-- The rim of the widened disc is the rim at its level. -/
theorem cap_rim (τ : ℝ) {p : planeDisc} (hp : ‖p.1‖ = 1) : D.cap τ p = D.level p τ := by
  have : discScale (1 / 2) p = p := Subtype.ext (by
    simp [discScale, hp, show (2 : ℝ)⁻¹ ≤ 1 by norm_num])
  rw [cap, if_neg (by rw [hp]; norm_num), this, hp]
  norm_num

/-- A point of a widened disc over the rim at a higher or equal level is a rim point. -/
theorem cap_eq_level {τ τ' : ℝ} (hτ : 0 < τ) (hle : τ ≤ τ') (hτ' : τ' ≤ 1 / 2) {p u : planeDisc}
    (hu : ‖u.1‖ = 1) (h : D.cap τ p = D.level u τ') : ‖p.1‖ = 1 ∧ τ = τ' ∧ p = u := by
  unfold cap at h
  split_ifs at h with hp
  · exact absurd ⟨_, h⟩ (D.level_notMem hu (hτ.trans_le hle))
  · rw [not_le] at hp
    have hp1 := mem_closedBall_zero_iff.1 p.2
    have hb : 0 ≤ τ * (2 * ‖p.1‖ - 1) ∧ τ * (2 * ‖p.1‖ - 1) ≤ τ :=
      ⟨mul_nonneg hτ.le (by linarith), mul_le_of_le_one_right hτ.le (by linarith)⟩
    obtain ⟨hs, ht⟩ := D.level_inj (by linarith [hb.1]) (by linarith [hb.2]) (by linarith) hτ' h
    have hr : ‖p.1‖ = 1 := by
      refine le_antisymm hp1 (not_lt.1 fun hlt => ?_)
      have : τ * (2 * ‖p.1‖ - 1) < τ := mul_lt_of_lt_one_right hτ (by linarith)
      linarith
    refine ⟨hr, by rw [hr] at ht; linarith, ?_⟩
    rw [← hs]
    exact Subtype.ext (by simp [discScale, hr, show (2 : ℝ)⁻¹ ≤ 1 by norm_num])

/-- A widened disc is embedded. -/
theorem injective_cap {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2) : Function.Injective (D.cap τ) := by
  have hb : ∀ p : planeDisc, ¬ ‖p.1‖ ≤ 1 / 2 → 0 < τ * (2 * ‖p.1‖ - 1) ∧
      τ * (2 * ‖p.1‖ - 1) ≤ 1 / 2 := fun p hp => by
    rw [not_le] at hp
    exact ⟨mul_pos hτ (by linarith),
      (mul_le_of_le_one_right hτ.le (by linarith [mem_closedBall_zero_iff.1 p.2])).trans hτ'⟩
  intro p q h
  unfold cap at h
  split_ifs at h with hp hq hq
  · exact eq_of_discScale_eq (D.isEmbedding_g.injective h) (by
      rw [max_eq_left hp, max_eq_left hq])
  · exact absurd ⟨_, h⟩ (D.level_notMem
      (norm_discScale (not_le.1 hq).le (not_le.1 hq).le) (hb q hq).1)
  · exact absurd ⟨_, h.symm⟩ (D.level_notMem
      (norm_discScale (not_le.1 hp).le (not_le.1 hp).le) (hb p hp).1)
  · obtain ⟨hs, ht⟩ := D.level_inj (by linarith [(hb p hp).1]) (hb p hp).2
      (by linarith [(hb q hq).1]) (hb q hq).2 h
    refine eq_of_discScale_eq hs ?_
    rw [show ‖p.1‖ = ‖q.1‖ by linarith [mul_left_cancel₀ hτ.ne' ht]]

/-- The sphere of level `τ`: a pushed copy of the disc, an annulus and a lifted widened disc. -/
def sphereMap (q : (planeDisc × I) × ℝ) : M :=
  if q.1.2 = 1 then D.C.push ((1 - q.2) / 2) (D.cap q.2 q.1.1)
  else D.C.push ((1 - q.2 * q.1.2) / 2) (D.level q.1.1 q.2)

/-- The spheres move continuously. -/
theorem continuousOn_sphereMap :
    ContinuousOn D.sphereMap (cylinderFrontier ×ˢ univ) := by
  have hA : IsClosed {q : (planeDisc × I) × ℝ | q.1.2 = 1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hB : IsClosed {q : (planeDisc × I) × ℝ | ‖q.1.1.1‖ = 1 ∨ q.1.2 = 0} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).union (isClosed_eq (by fun_prop) (by fun_prop))
  have h1 : ContinuousOn D.sphereMap {q | q.1.2 = 1} :=
    (D.C.continuous_push.comp ((by fun_prop : Continuous fun q : (planeDisc × I) × ℝ =>
      (1 - q.2) / 2).prodMk (D.continuous_cap.comp
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))).continuousOn.congr
      fun q hq => if_pos hq
  have h2 : ContinuousOn D.sphereMap {q | ‖q.1.1.1‖ = 1 ∨ q.1.2 = 0} :=
    (D.C.continuous_push.comp ((by fun_prop : Continuous fun q : (planeDisc × I) × ℝ =>
      (1 - q.2 * q.1.2) / 2).prodMk (D.continuous_level.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))).continuousOn.congr
      fun q hq => by
      rcases eq_or_ne q.1.2 1 with h | h
      · have hn : ‖q.1.1.1‖ = 1 :=
          hq.resolve_right (by rw [h]; exact one_ne_zero)
        simp [sphereMap, h, D.cap_rim _ hn]
      · exact if_neg h
  refine (h1.union_of_isClosed h2 hA hB).mono fun q hq => ?_
  rcases (hq.1 : q.1 ∈ cylinderFrontier) with h | h | h
  exacts [.inr (.inl h), .inr (.inr h), .inl h]

/-- Off the top, a point of a sphere on a lifted curve of the boundary or on the pushed disc. -/
theorem sphereMap_of_ne {q : planeDisc × I} {τ : ℝ} (h : q.2 ≠ 1) :
    D.sphereMap (q, τ) = D.C.push ((1 - τ * q.2) / 2) (D.level q.1 τ) :=
  if_neg h

/-- On the top, a point of a sphere on the lifted widened disc. -/
theorem sphereMap_top {q : planeDisc × I} {τ : ℝ} (h : q.2 = 1) :
    D.sphereMap (q, τ) = D.C.push ((1 - τ) / 2) (D.cap τ q.1) :=
  if_pos h

/-- Where a pushed point equals a pushed boundary point. -/
theorem push_eq_push_boundary {h h' : ℝ} (hh : 0 ≤ h) (hh2 : h ≤ 1 / 2) (hh' : 0 ≤ h')
    (hh2' : h' ≤ 1 / 2) {x a : M} (ha : a ∈ manifoldBoundary 3 M)
    (he : D.C.push h x = D.C.push h' a) : h ≤ h' ∧ (h = h' → x = a) := by
  rw [D.C.push_boundary hh' hh2' ⟨a, ha⟩] at he
  obtain ⟨h1, h2⟩ := D.C.le_height_of_push_eq hh hh2 he
  exact ⟨h1, fun h3 => h2 h3.symm⟩

/-- The spheres are disjoint and embedded. -/
theorem sphereMap_inj {q q' : planeDisc × I} (hq : q ∈ cylinderFrontier)
    (hq' : q' ∈ cylinderFrontier) {τ τ' : ℝ} (hτ : 0 < τ) (hτ2 : τ < 1 / 2) (hτ' : 0 < τ')
    (hτ2' : τ' < 1 / 2) (h : D.sphereMap (q, τ) = D.sphereMap (q', τ')) :
    q = q' ∧ τ = τ' := by
  -- each point is a pushed boundary point unless it is inside the bottom
  have height : ∀ (q : planeDisc × I) (τ : ℝ), 0 < τ → τ < 1 / 2 →
      0 ≤ (1 - τ * q.2) / 2 ∧ (1 - τ * q.2) / 2 ≤ 1 / 2 := fun q τ h0 h2 => by
    have := q.2.2
    constructor <;> nlinarith [this.1, this.2]
  have kind : ∀ (q : planeDisc × I) (τ : ℝ), q ∈ cylinderFrontier →
      (∃ a ∈ manifoldBoundary 3 M, D.sphereMap (q, τ) = D.C.push ((1 - τ * q.2) / 2) a ∧
        (q.2 = 1 ∧ a = D.cap τ q.1 ∨ ‖q.1.1‖ = 1 ∧ q.2 ≠ 1 ∧ a = D.level q.1 τ)) ∨
      (q.2 = 0 ∧ ‖q.1.1‖ < 1 ∧ D.sphereMap (q, τ) = D.C.push (1 / 2) (D.level q.1 τ)) := by
    intro q τ hq
    rcases eq_or_ne q.2 1 with h1 | h1
    · refine Or.inl ⟨_, D.cap_mem τ q.1, ?_, Or.inl ⟨h1, rfl⟩⟩
      rw [D.sphereMap_top h1, h1]
      simp
    rcases eq_or_ne ‖q.1.1‖ 1 with hn | hn
    · exact Or.inl ⟨_, (D.level_mem_boundary_iff _ _).2 hn, D.sphereMap_of_ne h1,
        Or.inr ⟨hn, h1, rfl⟩⟩
    · have h0 : q.2 = 0 := (hq.resolve_left hn).resolve_right h1
      refine Or.inr ⟨h0, (mem_closedBall_zero_iff.1 q.1.2).lt_of_ne hn, ?_⟩
      rw [D.sphereMap_of_ne h1, h0]
      simp
  have mixed : ∀ (q : planeDisc × I) (τ : ℝ), 0 < τ → τ < 1 / 2 → ∀ p : planeDisc, ‖p.1‖ < 1 →
      ∀ (t : ℝ), ∀ a ∈ manifoldBoundary 3 M,
      D.C.push (1 / 2) (D.level p t) ≠ D.C.push ((1 - τ * q.2) / 2) a := by
    intro q τ h0 h2 p hp t a ha he
    obtain ⟨h1, h1'⟩ := D.push_eq_push_boundary (by norm_num) le_rfl (height q τ h0 h2).1
      (height q τ h0 h2).2 ha he
    have := h1' (le_antisymm h1 (height q τ h0 h2).2)
    exact hp.ne ((D.level_mem_boundary_iff p t).1 (this ▸ ha))
  rcases kind q τ hq with ⟨a, ha, he, hca⟩ | ⟨h0, hn, he⟩ <;>
    rcases kind q' τ' hq' with ⟨a', ha', he', hca'⟩ | ⟨h0', hn', he'⟩
  · rw [he, he'] at h
    obtain ⟨h1, h1'⟩ := D.push_eq_push_boundary (height q τ hτ hτ2).1 (height q τ hτ hτ2).2
      (height q' τ' hτ' hτ2').1 (height q' τ' hτ' hτ2').2 ha' h
    obtain ⟨h2, -⟩ := D.push_eq_push_boundary (height q' τ' hτ' hτ2').1 (height q' τ' hτ' hτ2').2
      (height q τ hτ hτ2).1 (height q τ hτ hτ2).2 ha h.symm
    have hh : τ * q.2 = τ' * q'.2 := by linarith
    have haa := h1' (le_antisymm h1 h2)
    rcases hca with ⟨hs, rfl⟩ | ⟨hu, hs, rfl⟩ <;> rcases hca' with ⟨hs', rfl⟩ | ⟨hu', hs', rfl⟩
    · rw [hs, hs'] at hh
      have : τ = τ' := by simpa using hh
      subst this
      exact ⟨Prod.ext (D.injective_cap hτ hτ2.le haa) (hs.trans hs'.symm), rfl⟩
    · rw [hs] at hh
      have hle : τ ≤ τ' := by simp at hh; nlinarith [q'.2.2.2]
      obtain ⟨-, hττ, -⟩ := D.cap_eq_level hτ hle hτ2'.le hu' haa
      exact absurd (Subtype.ext (by
        have : τ' * (q'.2 : ℝ) = τ' * 1 := by simp at hh; linarith
        exact mul_left_cancel₀ hτ'.ne' this) : q'.2 = 1) hs'
    · rw [hs'] at hh
      have hle : τ' ≤ τ := by simp at hh; nlinarith [q.2.2.2]
      obtain ⟨-, hττ, -⟩ := D.cap_eq_level hτ' hle hτ2.le hu haa.symm
      exact absurd (Subtype.ext (by
        have : τ * (q.2 : ℝ) = τ * 1 := by simp at hh; linarith
        exact mul_left_cancel₀ hτ.ne' this) : q.2 = 1) hs
    · obtain ⟨hp, ht⟩ := D.level_inj (by linarith) hτ2.le (by linarith) hτ2'.le haa
      subst ht
      exact ⟨Prod.ext hp (Subtype.ext (mul_left_cancel₀ hτ.ne' hh)), rfl⟩
  · rw [he, he'] at h
    exact absurd h.symm (mixed q τ hτ hτ2 _ hn' _ a ha)
  · rw [he, he'] at h
    exact absurd h (mixed q' τ' hτ' hτ2' _ hn _ a' ha')
  · rw [he, he'] at h
    obtain ⟨hp, ht⟩ := D.level_inj (by linarith) hτ2.le (by linarith) hτ2'.le
      (D.C.injective_push _ h)
    exact ⟨Prod.ext hp (h0.trans h0'.symm), ht⟩

/-- The points of a sphere are pushed by at least half of one less its level. -/
theorem exists_push_eq_sphereMap (q : planeDisc × I) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ h x, (1 - τ) / 2 ≤ h ∧ h ≤ 1 / 2 ∧ D.sphereMap (q, τ) = D.C.push h x := by
  by_cases h : q.2 = 1
  · exact ⟨_, _, le_rfl, by linarith, D.sphereMap_top h⟩
  · exact ⟨_, _, by nlinarith [q.2.2.2], by nlinarith [q.2.2.1], D.sphereMap_of_ne h⟩

/-- The isotopy from the parallel copy of the disc to the capped one. -/
def slide (μ : ℝ) (p : planeDisc) : M :=
  D.C.push (min (μ / 4) ((1 - ‖p.1‖) / 2)) (D.level (discScale (1 - μ / 2) p) (1 / 4))

/-- The slide is continuous. -/
theorem continuous_slide : Continuous fun q : ℝ × planeDisc => D.slide q.1 q.2 :=
  D.C.continuous_push.comp ((by fun_prop : Continuous fun q : ℝ × planeDisc =>
    min (q.1 / 4) ((1 - ‖q.2.1‖) / 2)).prodMk (D.continuous_level.comp
      ((continuous_discScale.comp ((by fun_prop : Continuous fun q : ℝ × planeDisc =>
        1 - q.1 / 2).prodMk continuous_snd)).prodMk continuous_const)))

/-- The slide begins at the parallel copy. -/
theorem slide_zero (p : planeDisc) : D.slide 0 p = D.level p (1 / 4) := by
  have : (0 : ℝ) ≤ (1 - ‖p.1‖) / 2 := by linarith [mem_closedBall_zero_iff.1 p.2]
  simp [slide, discScale_one, min_eq_left this, D.C.push_zero]

/-- Each stage of the slide is embedded. -/
theorem injective_slide {μ : ℝ} (hμ' : μ ≤ 1) :
    Function.Injective (D.slide μ) := by
  have mixed : ∀ p q : planeDisc, ‖p.1‖ ≤ 1 - μ / 2 → 1 - μ / 2 < ‖q.1‖ →
      D.slide μ p ≠ D.slide μ q := by
    intro p q hp hq he
    have hq1 := mem_closedBall_zero_iff.1 q.2
    simp only [slide, min_eq_left (by linarith : μ / 4 ≤ (1 - ‖p.1‖) / 2),
      min_eq_right (by linarith : (1 - ‖q.1‖) / 2 ≤ μ / 4)] at he
    obtain ⟨h1, -⟩ := D.push_eq_push_boundary (by linarith) (by linarith) (by linarith)
      (by linarith) ((D.level_mem_boundary_iff _ _).2 (norm_discScale (by linarith) hq.le)) he
    linarith
  intro p q he
  have hp1 := mem_closedBall_zero_iff.1 p.2
  have hq1 := mem_closedBall_zero_iff.1 q.2
  rcases le_or_gt ‖p.1‖ (1 - μ / 2) with hp | hp <;> rcases le_or_gt ‖q.1‖ (1 - μ / 2) with hq | hq
  · simp only [slide, min_eq_left (by linarith : μ / 4 ≤ (1 - ‖p.1‖) / 2),
      min_eq_left (by linarith : μ / 4 ≤ (1 - ‖q.1‖) / 2)] at he
    obtain ⟨hs, -⟩ := D.level_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (D.C.injective_push _ he)
    exact eq_of_discScale_eq hs (by rw [max_eq_left hp, max_eq_left hq])
  · exact absurd he (mixed p q hp hq)
  · exact absurd he.symm (mixed q p hq hp)
  · simp only [slide, min_eq_right (by linarith : (1 - ‖p.1‖) / 2 ≤ μ / 4),
      min_eq_right (by linarith : (1 - ‖q.1‖) / 2 ≤ μ / 4)] at he
    have hb := fun (r : planeDisc) (hr : 1 - μ / 2 < ‖r.1‖) =>
      (D.level_mem_boundary_iff (discScale (1 - μ / 2) r) (1 / 4)).2
        (norm_discScale (by linarith) hr.le)
    obtain ⟨h1, h1'⟩ := D.push_eq_push_boundary (by linarith) (by linarith) (by linarith)
      (by linarith) (hb q hq) he
    obtain ⟨h2, -⟩ := D.push_eq_push_boundary (by linarith) (by linarith) (by linarith)
      (by linarith) (hb p hp) he.symm
    obtain ⟨hs, -⟩ := D.level_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (h1' (le_antisymm h1 h2))
    exact eq_of_discScale_eq hs (by rw [show ‖p.1‖ = ‖q.1‖ by linarith])

/-- The rim slides in the boundary. -/
theorem slide_rim {μ : ℝ} (hμ : 0 ≤ μ) {p : planeDisc} (hp : ‖p.1‖ = 1) :
    D.slide μ p = D.level p (1 / 4) := by
  have h1 : discScale (1 - μ / 2) p = p := Subtype.ext (by
    show (max (1 / 2) (max (1 - μ / 2) ‖p.1‖))⁻¹ • p.1 = p.1
    rw [hp, max_eq_right (by linarith : 1 - μ / 2 ≤ 1), max_eq_right (by norm_num), inv_one,
      one_smul])
  have h2 : min (μ / 4) ((1 - ‖p.1‖) / 2) = 0 := by
    rw [hp, sub_self, zero_div, min_eq_right (by linarith)]
  rw [slide, h1, h2, D.C.push_zero]

/-- The capped copy of the disc is in the boundary only at its rim. -/
theorem slide_one_mem_boundary_iff (p : planeDisc) :
    D.slide 1 p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine le_antisymm (mem_closedBall_zero_iff.1 p.2) (not_lt.1 fun hlt => ?_)
    exact D.C.push_notMem_boundary (lt_min (by norm_num) (by linarith))
      ((min_le_left _ _).trans (by norm_num)) _ h
  · rw [D.slide_rim zero_le_one h]
    exact (D.level_mem_boundary_iff _ _).2 h

/-- The sphere of level one quarter is the pushed union of the capped copy and the widened
disc. -/
theorem sphereMap_image :
    (fun q => D.sphereMap (q, 1 / 4)) '' cylinderFrontier =
      D.C.push (3 / 8) '' (range (D.slide 1) ∪ range (D.cap (1 / 4))) := by
  have hcomp : ∀ p : planeDisc, D.C.push (3 / 8) (D.slide 1 p) =
      D.C.push (3 / 8 + min (1 / 4) ((1 - ‖p.1‖) / 2) * (1 / 2))
        (D.level (discScale (1 / 2) p) (1 / 4)) := fun p => by
    have h0 : 0 ≤ min ((1 : ℝ) / 4) ((1 - ‖p.1‖) / 2) :=
      le_min (by norm_num) (by linarith [mem_closedBall_zero_iff.1 p.2])
    have h2 : min ((1 : ℝ) / 4) ((1 - ‖p.1‖) / 2) ≤ 1 / 4 := min_le_left _ _
    rw [slide, D.C.push_push h0 (h2.trans (by norm_num)) (by norm_num) (by norm_num) (by linarith)]
    norm_num
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    by_cases h1 : q.2 = 1
    · refine ⟨_, Or.inr ⟨q.1, rfl⟩, ?_⟩
      show _ = D.sphereMap _
      rw [D.sphereMap_top h1]
      norm_num
    refine ⟨D.slide 1 (discShrink ((1 + q.2) / 2) q.1), Or.inl ⟨_, rfl⟩, ?_⟩
    show _ = D.sphereMap _
    rw [hcomp, D.sphereMap_of_ne h1]
    have hs0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    have hs1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
    rcases eq_or_ne ‖q.1.1‖ 1 with hn | hn
    · have hsh := norm_discShrink (a := (1 + (q.2 : ℝ)) / 2) (by linarith) (by linarith) q.1
      rw [discScale_discShrink_of_norm (by linarith) (by linarith) (by linarith) hn]
      congr 1
      rw [hsh, hn, mul_one, min_eq_right (by linarith)]
      ring
    · have h0 : q.2 = 0 := (hq.resolve_left hn).resolve_right h1
      have hsh := norm_discShrink (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) q.1
      simp only [h0, Icc.coe_zero, add_zero, mul_zero, sub_zero]
      rw [discScale_half_discShrink]
      congr 1
      rw [hsh, min_eq_left (by linarith [mem_closedBall_zero_iff.1 q.1.2])]
      norm_num
  · rintro ⟨_, ⟨p, rfl⟩ | ⟨p, rfl⟩, rfl⟩
    · rw [hcomp]
      rcases le_or_gt ‖p.1‖ (1 / 2) with hp | hp
      · refine ⟨(discScale (1 / 2) p, 0), Or.inr (Or.inl rfl), ?_⟩
        show D.sphereMap _ = _
        rw [D.sphereMap_of_ne zero_ne_one, min_eq_left (by linarith)]
        norm_num
      · have hp1 := mem_closedBall_zero_iff.1 p.2
        have hu := norm_discScale hp.le (le_refl ‖p.1‖ |>.trans' hp.le)
        let s : I := ⟨2 * ‖p.1‖ - 1, by linarith, by linarith⟩
        refine ⟨(discScale (1 / 2) p, s), Or.inl hu, ?_⟩
        show D.sphereMap _ = _
        rw [min_eq_right (by linarith)]
        by_cases hs : s = 1
        · have hn : ‖p.1‖ = 1 := by
            have := congrArg Subtype.val hs
            simp [s] at this
            linarith
          rw [D.sphereMap_top hs, D.cap_rim _ hu, hn]
          norm_num
        · rw [D.sphereMap_of_ne hs]
          congr 1
          simp only [s]
          ring
    · exact ⟨(p, 1), Or.inr (Or.inr rfl), by
        show D.sphereMap _ = _
        rw [D.sphereMap_top rfl]
        norm_num⟩

/-- The sphere of level one quarter bounds a ball in the pushed manifold, so the capped copy of
the disc and the widened disc bound a ball. -/
theorem boundsBall [T2Space M] [CompactSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hirr : Canon.IsIrreducible M) :
    BoundsBall (range (D.slide 1) ∪ range (D.cap (1 / 4))) := by
  classical
  obtain ⟨Θ, hΘ⟩ := exists_homeomorph_cylinder_closedBall
  let S₂ := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : CompactSpace S₂ := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hS₂ : IsTopologicalManifoldWithBoundary 2 S₂ :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  let u : S₂ → planeDisc × I := Θ.symm ∘ inclusion sphere_subset_closedBall
  have hu : ∀ x, u x ∈ cylinderFrontier := fun x => (hΘ _).1 (by
    simp only [u, Function.comp_apply, Θ.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 x.2)
  have hui : Function.Injective u := Θ.symm.injective.comp (inclusion_injective _)
  have hur : range u = cylinderFrontier := (range_subset_iff.2 hu).antisymm fun p hp =>
    ⟨⟨(Θ p).1, mem_sphere_zero_iff_norm.2 ((hΘ p).2 hp)⟩, Θ.symm_apply_apply p⟩
  -- the family of spheres, parametrised by the line
  let φ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let lev : Ioo (-1 : ℝ) 1 → ℝ := fun t => (1 + t) / 4
  have hlev : ∀ t, 0 < lev t ∧ lev t < 1 / 2 := fun t => by
    simp only [lev]; constructor <;> linarith [t.2.1, t.2.2]
  let Q : S₂ × ℝ → M := fun x => D.sphereMap (u x.1, lev (φ x.2))
  have hQc : Continuous Q := D.continuousOn_sphereMap.comp_continuous
    (((Θ.symm.continuous.comp (continuous_inclusion _)).comp continuous_fst).prodMk
      ((by fun_prop : Continuous lev).comp (φ.continuous.comp continuous_snd)))
    fun x => ⟨hu x.1, trivial⟩
  have hQi : Function.Injective Q := fun x y h => by
    obtain ⟨h1, h2⟩ := D.sphereMap_inj (hu x.1) (hu y.1) (hlev _).1 (hlev _).2 (hlev _).1
      (hlev _).2 h
    refine Prod.ext (hui h1) (φ.injective (Subtype.ext ?_))
    simp only [lev] at h2
    linarith
  have hQ : IsOpenEmbedding Q := .of_continuous_injective_isOpenMap hQc hQi
    (isOpenMap_of_injective_boundary hS₂.prod_real hM hQc hQi fun x hx => by
      rw [hS₂.mem_manifoldBoundary_prod_real_iff, manifoldBoundary,
        manifoldInterior_eq_univ_of_chartedSpace, compl_univ] at hx
      exact hx.elim)
  let t₀ : ℝ := φ.symm ⟨0, by simp⟩
  have hlev₀ : lev (φ t₀) = 1 / 4 := by simp [lev, t₀]
  let mid : S₂ → M := fun x => Q (x, t₀)
  have hmid : IsEmbedding mid := hQ.isEmbedding.comp (isEmbedding_prodMkLeft t₀)
  have hmidr : range mid = D.C.push (3 / 8) '' (range (D.slide 1) ∪ range (D.cap (1 / 4))) := by
    rw [← D.sphereMap_image, ← hur, ← range_comp]
    simp only [mid, Q, hlev₀]
    rfl
  let e : S₂ ≃ₜ range mid := hmid.toHomeomorph
  have h2 : IsTwoSided (range mid) := by
    refine ⟨fun p => Q (e.symm p.1, φ.symm p.2),
      hQ.comp (e.symm.prodCongr φ.symm).isOpenEmbedding, fun x => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply x)
  obtain ⟨B, hB, hBs⟩ := hirr.2 _ ⟨e.symm⟩ h2
  -- no point of the sphere is low in the collar
  have hlow : ∀ (a : manifoldBoundary 3 M) (t : Ico (0 : ℝ) 1), (t : ℝ) < 3 / 8 →
      D.C.collar (a, t) ∉ range mid := by
    rintro a t ht ⟨x, hx⟩
    obtain ⟨h, y, hh, hh', he⟩ :=
      D.exists_push_eq_sphereMap (u x) (τ := 1 / 4) (by norm_num)
    have : mid x = D.C.push h y := by simp only [mid, Q, hlev₀]; exact he
    linarith [(D.C.le_height_of_push_eq (by linarith) hh' (this.symm.trans hx)).1]
  let F : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if h : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then B ⟨v, h⟩ else B ⟨0, by simp⟩
  have hF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F p = B p := fun p => dif_pos p.2
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hB.continuous.congr fun p => (hF p).symm
  have hb : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  obtain ⟨hBo, hBi⟩ := isOpen_image_and_subset_manifoldInterior hM isOpen_ball (hFc.mono hb)
    fun v hv w hw h => by
      rw [hF ⟨v, hb hv⟩, hF ⟨w, hb hw⟩] at h
      exact congrArg Subtype.val (hB.injective h)
  have hBP : range B ⊆ range (D.C.push (3 / 8)) := by
    refine fun y hy => D.C.mem_range_push (by norm_num) (by norm_num) ?_
    rintro ⟨a, t⟩ rfl
    by_contra ht
    rw [not_le] at ht
    set P : Set M := (fun s => D.C.collar (a, s)) '' {s : Ico (0 : ℝ) 1 | (s : ℝ) ≤ t}
    have hPpre : IsPreconnected P := by
      refine IsPreconnected.image ?_ _
        (D.C.isOpenEmbedding.continuous.comp (Continuous.prodMk_right a)).continuousOn
      refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
      convert isPreconnected_Icc (a := (0 : ℝ)) (b := (t : ℝ))
      ext s
      exact ⟨fun ⟨r, hr, hrs⟩ => hrs ▸ ⟨r.2.1, hr⟩,
        fun hs => ⟨⟨s, hs.1, hs.2.trans_lt t.2.2⟩, hs.2, rfl⟩⟩
    have hPsub : P ⊆ F '' ball 0 1 ∪ (range B)ᶜ := by
      rintro _ ⟨s, hs, rfl⟩
      refine (em (D.C.collar (a, s) ∈ range B)).imp ?_ id
      rintro ⟨p, hp⟩
      rcases (mem_closedBall_zero_iff.1 p.2).eq_or_lt with h1 | h1
      · exact absurd (hBs.subset ⟨p, h1, hp⟩) (hlow a s (lt_of_le_of_lt hs ht))
      · exact ⟨p.1, mem_ball_zero_iff.2 h1, (hF p).trans hp⟩
    have hdisj : Disjoint (F '' ball 0 1) (range B)ᶜ := by
      rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ h
      exact h ⟨⟨v, hb hv⟩, (hF ⟨v, hb hv⟩).symm⟩
    have h0 : (a : M) ∈ P := ⟨⟨0, by simp⟩, t.2.1, D.C.collar_zero a⟩
    have hat : D.C.collar (a, t) ∈ P := ⟨t, le_refl (t : ℝ), rfl⟩
    rcases hPpre.subset_or_subset hBo (isCompact_range hB.continuous).isClosed.isOpen_compl
      hdisj hPsub with h | h
    · exact (a.2 : (a : M) ∈ manifoldBoundary 3 M) (hBi (h h0))
    · exact h hat hy
  have hP : IsEmbedding (D.C.push (3 / 8)) :=
    ((D.C.continuous_push.comp (Continuous.prodMk_right (3 / 8 : ℝ))).isClosedEmbedding
      (D.C.injective_push _)).isEmbedding
  let B' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := fun p =>
    hP.toHomeomorph.symm ⟨B p, hBP (mem_range_self p)⟩
  have hB' : IsEmbedding B' :=
    hP.toHomeomorph.symm.isEmbedding.comp (hB.codRestrict _ fun p => hBP (mem_range_self p))
  have hPB : ∀ p, D.C.push (3 / 8) (B' p) = B p := fun p =>
    congrArg Subtype.val (hP.toHomeomorph.apply_symm_apply ⟨B p, hBP (mem_range_self p)⟩)
  refine ⟨B', hB', image_injective.2 hP.injective ?_⟩
  rw [← image_comp, show D.C.push (3 / 8) ∘ B' = B from funext hPB, hBs, hmidr]

include D in
/-- The disc is isotopic into the boundary through embedded discs. -/
theorem isIsotopicIntoBoundary [T2Space M] [CompactSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hirr : Canon.IsIrreducible M) :
    Manifold3.IsIsotopicIntoBoundary S := by
  have hE : IsEmbedding (D.slide 1) :=
    ((D.continuous_slide.comp (Continuous.prodMk_right (1 : ℝ))).isClosedEmbedding
      (D.injective_slide le_rfl)).isEmbedding
  have hcap : IsEmbedding (D.cap (1 / 4)) :=
    ((D.continuous_cap.comp (Continuous.prodMk_right (1 / 4 : ℝ))).isClosedEmbedding
      (D.injective_cap (τ := 1 / 4) (by norm_num) (by norm_num))).isEmbedding
  have hrim : D.slide 1 '' {p | ‖p.1‖ = 1} = D.cap (1 / 4) '' {p | ‖p.1‖ = 1} :=
    image_congr fun p hp => (D.slide_rim zero_le_one hp).trans (D.cap_rim _ hp).symm
  have hint : range (D.slide 1) ∩ range (D.cap (1 / 4)) ⊆ D.slide 1 '' {p | ‖p.1‖ = 1} := by
    rintro _ ⟨⟨p, rfl⟩, q, hq⟩
    exact mem_image_of_mem _ ((D.slide_one_mem_boundary_iff p).1 (hq ▸ D.cap_mem _ q))
  obtain ⟨k, hk, hk0, hk1, hkb⟩ := isBoundaryParallel_range_of_boundsBall hE hcap hrim hint
    (range_subset_iff.2 (D.cap_mem _)) (D.boundsBall hM hirr)
  let e1 : planeDisc ≃ₜ range (D.slide 1) := hE.toHomeomorph
  let eS : S ≃ₜ planeDisc :=
    (D.isEmbedding_f.toHomeomorph.trans (Homeomorph.setCongr D.range_f)).symm
  have heS : ∀ x : S, D.f (eS x) = x := fun x => congrArg Subtype.val (eS.symm_apply_apply x)
  let late : S × I → M := fun z => k (e1 (eS z.1), projIcc 0 1 zero_le_one (3 * z.2 - 2))
  let H : S × I → M := fun z => if (z.2 : ℝ) ≤ 1 / 3 then D.level (eS z.1) (3 / 4 * z.2)
    else if (z.2 : ℝ) ≤ 2 / 3 then D.slide (3 * z.2 - 1) (eS z.1) else late z
  have hlate : Continuous late := hk.continuous.comp
    ((e1.continuous.comp (eS.continuous.comp continuous_fst)).prodMk
      (continuous_projIcc.comp (by fun_prop)))
  have hHc : Continuous H := by
    refine Continuous.if_le (D.continuous_level.comp
      ((eS.continuous.comp continuous_fst).prodMk (by fun_prop)))
      (Continuous.if_le (D.continuous_slide.comp
        ((by fun_prop : Continuous fun z : S × I => 3 * (z.2 : ℝ) - 1).prodMk
          (eS.continuous.comp continuous_fst))) hlate (by fun_prop) continuous_const
        fun z hz => ?_) (by fun_prop) continuous_const fun z hz => ?_
    · simp only [late]
      rw [hz, show (3 * (2 / 3) - 2 : ℝ) = 0 by norm_num,
        show (3 * (2 / 3) - 1 : ℝ) = 1 by norm_num, projIcc_left]
      exact (hk0 (e1 (eS z.1))).symm
    · rw [hz, if_pos (by norm_num), show (3 / 4 * (1 / 3) : ℝ) = 1 / 4 by norm_num,
        show (3 * (1 / 3) - 1 : ℝ) = 0 by norm_num, D.slide_zero]
  have hSc : CompactSpace S := by
    have : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    exact eS.symm.compactSpace
  have hM' := TopManifold.boundary_eq_other_of_other hM
  have hS' := TopManifold.boundary_eq_other_of_other D.isProperlyEmbedded.isSurface
  refine ⟨H, hHc, fun t => ((hHc.comp (Continuous.prodMk_left t)).isClosedEmbedding
    fun x y hxy => eS.injective ?_).isEmbedding, fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · simp only [H, Function.comp_apply] at hxy
    split_ifs at hxy with h1 h2
    · exact (D.level_inj (by linarith [t.2.1]) (by linarith) (by linarith [t.2.1]) (by linarith)
        hxy).1
    · exact D.injective_slide (by linarith) hxy
    · exact e1.injective (Prod.ext_iff.1 (hk.injective hxy)).1
  · simp [H, D.level_zero, heS]
  · rw [hM']
    simp only [H, late]
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    norm_num
    exact hk1 _
  · rw [hM']
    rw [hS'] at hx
    have hn : ‖(eS x).1‖ = 1 := by
      rw [← D.mem_boundary_f, heS]
      exact (D.isProperlyEmbedded.mem_boundary_iff x).1 hx
    simp only [H, late]
    split_ifs with h1 h2
    · exact (D.level_mem_boundary_iff _ _).2 hn
    · rw [D.slide_rim (by linarith) hn]
      exact (D.level_mem_boundary_iff _ _).2 hn
    · refine hkb _ ?_ _
      rw [← image_manifoldBoundary (n := 2) e1]
      exact mem_image_of_mem _ (mem_manifoldBoundary_closedBall_iff.2 hn)

end DiscSphere

end Canon
