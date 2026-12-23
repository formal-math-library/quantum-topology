/-
Smooth shifts along the collar of a cut frame and parallel surfaces in its slab.
-/
import Canon.Lemmas.Manifold.HalfSpaceBoundaryPaths
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutFunction
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Shifts along the collar

A cut frame shifts its manifold smoothly and injectively onto the part above a height of the
collar, keeping the levels of the slab. The levels of the slab are smooth two-sided surfaces.

## Main results

* `Canon.CutFrame.exists_collarShift`
* `Canon.CutFrame.isSmoothTwoSidedSurface_levelSurface`

This file contains lemmas and an auxiliary definition only.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A smooth increasing function that takes `0` to `d` and is the identity from `b` on. -/
theorem exists_shiftProfile {d b : ℝ} (hd : 0 < d) (hdb : d < b) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ σ 0 = d ∧ ∀ t, b ≤ t → σ t = t := by
  let w : ℝ → ℝ := fun t => Real.smoothTransition ((b - t) / (b - d))
  have hbd : 0 < b - d := sub_pos.2 hdb
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hw1 : ∀ t, t ≤ d → w t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hbd).2 (by linarith))
  have hw0 : ∀ t, b ≤ t → w t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hbd.le)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := d) (b := b)).exists_bound_of_continuousOn
    ((hw.continuous_deriv (by simp)).continuousOn)
  have hbound : ∀ t, |deriv w t| ≤ max K 0 := fun t => by
    rcases lt_or_ge t d with h | h
    · have he : w =ᶠ[𝓝 t] fun _ => 1 := eventuallyEq_of_mem (Iio_mem_nhds h) fun s hs => hw1 s hs.le
      simp [he.deriv_eq]
    rcases lt_or_ge b t with h' | h'
    · have he : w =ᶠ[𝓝 t] fun _ => 0 :=
        eventuallyEq_of_mem (Ioi_mem_nhds h') fun s hs => hw0 s hs.le
      simp [he.deriv_eq]
    exact (hK t ⟨h, h'⟩).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt (d * max K 0)
  let a : ℝ := d / (n + 1)
  let f : ℝ → ℝ := fun t => t + a * w t
  have ha : 0 < a := div_pos hd (by positivity)
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.mul hw)
  have hfd : ∀ t, 0 < deriv f t := fun t => by
    have h : HasDerivAt f (1 + a * deriv w t) t :=
      (hasDerivAt_id t).add ((hw.differentiable (by simp) t).hasDerivAt.const_mul a)
    rw [h.deriv]
    have h1 : a * max K 0 < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hbound t) ha.le
    nlinarith [neg_abs_le (deriv w t), ha]
  have hfn : ∀ m : ℕ, ContDiff ℝ ∞ f^[m] := fun m => by
    induction m with
    | zero => exact contDiff_id
    | succ m ih => exact iterate_succ' f m ▸ hf.comp ih
  refine ⟨f^[n + 1], hfn _, ?_, ?_, fun t ht => ?_⟩
  · intro t
    have h : ∀ m : ℕ, ∃ c, 0 < c ∧ HasDerivAt f^[m] c t := fun m => by
      induction m with
      | zero => exact ⟨1, one_pos, hasDerivAt_id t⟩
      | succ m ih =>
        obtain ⟨c, hc, hd'⟩ := ih
        rw [iterate_succ']
        exact ⟨_, mul_pos (hfd _) hc, ((hf.differentiable (by simp) _).hasDerivAt).comp t hd'⟩
    obtain ⟨c, hc, hd'⟩ := h (n + 1)
    rw [hd'.deriv]
    exact hc
  · have h : ∀ m : ℕ, m ≤ n + 1 → f^[m] 0 = m * a := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        rw [iterate_succ_apply', ih (by omega)]
        have hle : (m : ℝ) * a ≤ d := by
          have hm' : (m : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : m ≤ n + 1)
          calc (m : ℝ) * a ≤ (n + 1) * a := mul_le_mul_of_nonneg_right hm' ha.le
            _ = d := by simp only [a]; field_simp
        simp only [f, hw1 _ hle]
        push_cast
        ring
    rw [h _ le_rfl]
    simp only [a]
    push_cast
    field_simp
  · have hfix : IsFixedPt f t := by simp [IsFixedPt, f, hw0 t ht]
    exact (hfix.iterate _).eq

namespace CutFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (D : CutFrame S)

/-- A level of the slab. -/
def levelSurface (r : ℝ) : Set M := D.slab '' {q | (q.2 : ℝ) = r}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point is on a level when it is in the slab with that level. -/
theorem mem_levelSurface_iff {r : ℝ} {z : M} :
    z ∈ D.levelSurface r ↔ z ∈ range D.slab ∧ D.level z = r := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨mem_range_self q, (D.level_slab q).trans hq⟩
  · rintro ⟨⟨q, rfl⟩, hq⟩
    exact ⟨q, (D.level_slab q).symm.trans hq, rfl⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A boundary point in the collar has height zero. -/
theorem eq_zero_of_collar_mem_boundary {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1}
    (h : D.collar p ∈ manifoldBoundary 3 M) : (p.2 : ℝ) = 0 :=
  congrArg (fun q => (q.2 : ℝ)) (D.isCollar.isOpenEmbedding.injective
    (D.isCollar.apply_zero ⟨D.collar p, h⟩)).symm

/-- On the boundary the height does not change along the tangent vectors. -/
theorem mfderiv_height_eq_zero {x : M} (hx : x ∈ manifoldBoundary 3 M)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x v = (0 : ℝ) := by
  have hxr : x ∈ range D.collar := ⟨_, D.isCollar.apply_zero ⟨x, hx⟩⟩
  have hO := D.isCollar.isOpenEmbedding.isOpen_range
  refine Manifold.HalfSpace.mfderiv_eq_zero_of_const_on_boundary
    (by rwa [← manifoldBoundary_eq_boundary])
    ((D.isCollar.smooth_height.contMDiffAt (hO.mem_nhds hxr)).mdifferentiableAt (by simp)) ?_ hv
  filter_upwards [hO.mem_nhds hxr] with y hy hyb
  rw [← manifoldBoundary_eq_boundary] at hyb
  obtain ⟨p, rfl⟩ := hy
  have hx0 : D.height x = 0 := by
    conv_lhs => rw [← show D.collar (⟨x, hx⟩, ⟨0, by simp⟩) = x from D.isCollar.apply_zero ⟨x, hx⟩]
    rw [D.isCollar.height_apply]
  rw [D.isCollar.height_apply, D.eq_zero_of_collar_mem_boundary hyb, hx0]

/-- On the boundary the vectors that keep the height are tangent to it. -/
theorem apply_zero_of_mfderiv_height {x : M} (hx : x ∈ manifoldBoundary 3 M)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x v = (0 : ℝ)) : v 0 = 0 := by
  obtain ⟨u, -, hu⟩ := D.exists_vertical ⟨_, D.isCollar.apply_zero ⟨x, hx⟩⟩
  have hu0 : u 0 ≠ 0 := fun h => hu (D.mfderiv_height_eq_zero hx h)
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x
  have h : L (v - (v 0 / u 0) • u) = 0 := D.mfderiv_height_eq_zero hx (by simp [hu0])
  rw [map_sub, map_smul, show L v = 0 from hv, zero_sub, neg_eq_zero, smul_eq_mul] at h
  exact (div_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_right hu)).resolve_right hu0

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Up to the depth the level does not change along the collar's vertical directions. -/
theorem mfderiv_level_eq_zero_of_proj {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1}
    (hp : (p.2 : ℝ) ≤ D.depth) (hps : D.collar p ∈ range D.slab) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj (D.collar p) v = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.collar p) v = (0 : ℝ) := by
  have hq := (D.collar_mem_slab p hp).1 hps
  have hpr := ((D.isCollar.smooth_proj.contMDiffAt
    (D.isCollar.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p))
      ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hlp : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj (D.collar p)) := by
    rw [D.isCollar.proj_apply]
    exact (D.smooth_level.contMDiffAt (D.isOpenEmbedding.isOpen_range.mem_nhds hq)
      ).mdifferentiableAt (by simp)
  rw [((hlp.hasMFDerivAt.comp _ hpr).congr_of_eventuallyEq
    (EventuallyEq.symm (D.level_proj p hp hq))).mfderiv]
  exact (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj (D.collar p))) hv).trans (map_zero _)

/-- A tangent vector changes the level, at every point of the slab. -/
theorem exists_tangent_mfderiv_level {x : M} (hxs : x ∈ range D.slab) :
    ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level x v ≠ (0 : ℝ) := by
  obtain ⟨v, hv⟩ := D.regular x hxs
  by_cases hxb : x ∈ (𝓡∂ 3).boundary M
  swap
  · exact ⟨v, fun h => absurd h hxb, hv⟩
  rw [← manifoldBoundary_eq_boundary] at hxb
  obtain ⟨p, rfl⟩ : x ∈ range D.collar := ⟨_, D.isCollar.apply_zero ⟨x, hxb⟩⟩
  have hp : (p.2 : ℝ) ≤ D.depth := (D.eq_zero_of_collar_mem_boundary hxb).trans_le D.depth_pos.le
  obtain ⟨u, hu, huh⟩ := D.exists_vertical (mem_range_self p)
  have hu0 : u 0 ≠ 0 := fun h => huh (D.mfderiv_height_eq_zero hxb h)
  have hlu := D.mfderiv_level_eq_zero_of_proj hp hxs hu
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.collar p)
  refine ⟨v - (v 0 / u 0) • u, fun _ => by simp [hu0], ?_⟩
  show L (v - (v 0 / u 0) • u) ≠ 0
  rw [map_sub, map_smul, show L u = 0 from hlu, smul_zero, sub_zero]
  exact hv

/-- The levels of the slab are smooth two-sided surfaces. -/
theorem isSmoothTwoSidedSurface_levelSurface [T2Space M] [CompactSpace M] (hS : IsClosed S)
    {r : ℝ} (hr : |r| < 3) : IsSmoothTwoSidedSurface (D.levelSurface r) := by
  have hcl : IsClosed (D.levelSurface r) := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
    let t : Ioo (-3 : ℝ) 3 := ⟨r, abs_lt.1 hr⟩
    convert (isCompact_range (D.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk (continuous_const (y := t))))).isClosed using 1
    ext z
    constructor
    · rintro ⟨⟨s, t'⟩, hq, rfl⟩
      obtain rfl : t' = t := Subtype.ext hq
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(s, t), rfl, rfl⟩
  refine ⟨hcl, range D.slab, fun z => D.level z - r, D.isOpenEmbedding.isOpen_range,
    D.smooth_level.sub contMDiffOn_const, ?_, fun x hx => ?_⟩
  · ext z
    rw [D.mem_levelSurface_iff]
    exact and_congr_right fun _ => sub_eq_zero.symm
  obtain ⟨hxs, -⟩ := D.mem_levelSurface_iff.1 hx
  have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun z => D.level z - r) x
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level x) := by
    have h := ((D.smooth_level.contMDiffAt
      (D.isOpenEmbedding.isOpen_range.mem_nhds hxs)).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (h.sub (hasMFDerivAt_const r x)).congr_mfderiv (sub_zero _)
  rw [hd.mfderiv]
  exact D.exists_tangent_mfderiv_level hxs

/-- **The shift along the collar.** The manifold goes smoothly, with injective differentials, by an
embedding onto the part above a height of the collar; the boundary goes to that height and the
levels of the slab are kept. -/
theorem exists_collarShift [T2Space M] [CompactSpace M] {d : ℝ} (hd0 : 0 < d)
    (hd : d < D.depth) :
    ∃ Θ : M → M, ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ Θ ∧
      (∀ x, Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) Θ x)) ∧ IsClosedEmbedding Θ ∧
      range Θ = (D.collar '' {q | (q.2 : ℝ) < d})ᶜ ∧
      (∀ a, Θ a ∈ D.collar '' {q | (q.2 : ℝ) = d} ↔ a ∈ manifoldBoundary 3 M) ∧
      (∀ x, x ∉ D.collar '' {q | (q.2 : ℝ) ≤ D.depth} → Θ x = x) ∧
      (∀ x, Θ x ∈ range D.slab ↔ x ∈ range D.slab) ∧
      (∀ x ∈ range D.slab, D.level (Θ x) = D.level x) ∧
      (∀ x ∈ range D.collar, D.proj (Θ x) = D.proj x) ∧
      ∀ x ∈ range D.collar, ∀ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (Θ x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) Θ x v) = (0 : ℝ) →
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x v = (0 : ℝ) := by
  classical
  obtain ⟨σ, hσ, hσd, hσ0, hσb⟩ := exists_shiftProfile hd0 hd
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσd
  have hT := D.depth_lt
  have hmem : ∀ t : Ico (0 : ℝ) 1, σ t ∈ Ico (0 : ℝ) 1 := fun t => by
    refine ⟨hd0.le.trans (hσ0.symm.trans_le (hmono.monotone t.2.1)), ?_⟩
    rcases le_or_gt (t : ℝ) D.depth with h | h
    · exact (hmono.monotone h).trans_lt ((hσb _ le_rfl).trans_lt hT)
    · exact (hσb _ h.le).trans_lt t.2.2
  have hle : ∀ t : ℝ, t ≤ D.depth → σ t ≤ D.depth := fun t ht =>
    (hmono.monotone ht).trans_eq (hσb _ le_rfl)
  let Θ : M → M := fun z =>
    if hz : z ∈ range D.collar then D.collar (hz.choose.1, ⟨_, hmem hz.choose.2⟩) else z
  have hco := D.isCollar.isOpenEmbedding
  have hΘc : ∀ q, Θ (D.collar q) = D.collar (q.1, ⟨σ q.2, hmem q.2⟩) := fun q => by
    have h : D.collar q ∈ range D.collar := mem_range_self q
    simp only [Θ, dif_pos h]
    rw [show h.choose = q from hco.injective h.choose_spec]
  have hK : IsClosed (D.collar '' {q | (q.2 : ℝ) ≤ D.depth}) :=
    (D.isCompact_collar_le hT).isClosed
  have hfix : ∀ z, z ∉ D.collar '' {q | (q.2 : ℝ) ≤ D.depth} → Θ z = z := fun z hz => by
    by_cases h : z ∈ range D.collar
    · obtain ⟨q, rfl⟩ := h
      rw [hΘc]
      exact congrArg D.collar (Prod.ext rfl (Subtype.ext (hσb _
        (le_of_not_ge fun h' => hz ⟨q, h', rfl⟩))))
    · simp only [Θ, dif_neg h]
  have hrng : ∀ z, Θ z ∈ range D.collar ↔ z ∈ range D.collar := fun z => by
    refine ⟨fun h => ?_, fun ⟨q, hq⟩ => hq ▸ (hΘc q).symm ▸ mem_range_self _⟩
    by_contra hz
    rw [hfix z fun h' => hz (image_subset_range _ _ h')] at h
    exact hz h
  have hcont : Continuous Θ := continuous_iff_continuousAt.2 fun z => by
    by_cases h : z ∈ range D.collar
    · obtain ⟨q, rfl⟩ := h
      refine hco.continuousAt_iff.1 (Continuous.continuousAt ?_)
      rw [show Θ ∘ D.collar = fun q => D.collar (q.1, ⟨σ q.2, hmem q.2⟩) from funext hΘc]
      exact hco.continuous.comp (continuous_fst.prodMk
        ((hσ.continuous.comp (by fun_prop)).subtype_mk _))
    · exact continuousAt_id.congr (eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds fun h' =>
        h (image_subset_range _ _ h')) fun y hy => (hfix y hy).symm)
  have hinj : Injective Θ := fun z w e => by
    by_cases hz : z ∈ range D.collar
    · obtain ⟨a, rfl⟩ := hz
      obtain ⟨b, rfl⟩ : w ∈ range D.collar := (hrng w).1 (e ▸ (hrng _).2 (mem_range_self a))
      rw [hΘc, hΘc] at e
      have e' := hco.injective e
      exact congrArg D.collar (Prod.ext (congrArg (fun q => q.1) e')
        (Subtype.ext (hmono.injective (congrArg (fun q => (q.2 : ℝ)) e'))))
    · have hw : w ∉ range D.collar := fun h => hz ((hrng z).1 (e.symm ▸ (hrng w).2 h))
      rwa [hfix z fun h => hz (image_subset_range _ _ h),
        hfix w fun h => hw (image_subset_range _ _ h)] at e
  -- the height and the projection after the shift
  have hτ : ∀ x ∈ range D.collar, D.height (Θ x) = σ (D.height x) ∧ D.proj (Θ x) = D.proj x := by
    rintro _ ⟨q, rfl⟩
    rw [hΘc, D.isCollar.height_apply, D.isCollar.height_apply, D.isCollar.proj_apply,
      D.isCollar.proj_apply]
    exact ⟨rfl, rfl⟩
  -- the smoothness
  obtain ⟨n, ι, hι, -, hιd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 3) (M := M)
  let m : ℝ := (D.depth + 1) / 2
  let b : ℝ := (D.depth + m) / 2
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition ((m - t) / (m - b))
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hb : D.depth < b ∧ b < m ∧ m < 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [m, b] <;> linarith
  have hψ1 : ∀ t, t ≤ b → ψ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hb.2.1)).2 (by linarith))
  have hψ0 : ∀ t, m ≤ t → ψ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 hb.2.1.le))
  let P : M → EuclideanSpace ℝ (Fin n) × ℝ := fun y => (ι (D.proj y), D.height y)
  have hPs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ P (range D.collar) :=
    (hι.comp_contMDiffOn D.isCollar.smooth_proj).prodMk_space D.isCollar.smooth_height
  have hPd : ∀ y ∈ range D.collar,
      Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) P y) := fun y hy => by
    have hn := hco.isOpen_range.mem_nhds hy
    have h1 := ((D.isCollar.smooth_proj.contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((D.isCollar.smooth_height.contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := ((hι (D.proj y)).mdifferentiableAt (by simp)).hasMFDerivAt
    set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj y
    set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι (D.proj y)
    set C : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height y
    have h : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) P y ((B.comp A).prod C) :=
      ⟨((h3.comp y h1).1.prodMk h2.1), (h3.comp y h1).2.prodMk h2.2⟩
    rw [h.mfderiv]
    refine (injective_iff_map_eq_zero ((B.comp A).prod C)).2 fun v hv => ?_
    exact D.isCollar.injective_mfderiv y hy v
      (hιd (D.proj y) ((congrArg Prod.fst hv).trans (map_zero B).symm)) (congrArg Prod.snd hv)
  let jm : (ℝ → ℝ) → M → EuclideanSpace ℝ (Fin n) × ℝ := fun s y =>
    if y ∈ range D.collar then ψ (s (D.height y)) • (ι (D.proj y), s (D.height y)) else 0
  have hj : ∀ s : ℝ → ℝ, ContDiff ℝ ∞ s → (∀ t, m ≤ t → m ≤ s t) →
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × ℝ) ∞ (jm s) := fun s hs hsm y => by
    have hK' : IsClosed (D.collar '' {q | (q.2 : ℝ) ≤ m}) :=
      (D.isCompact_collar_le hb.2.2).isClosed
    by_cases hy : y ∈ range D.collar
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (eventuallyEq_of_mem (hco.isOpen_range.mem_nhds hy) fun z hz => if_pos hz)
      exact (((hψ.comp hs).contMDiff.comp_contMDiffOn D.isCollar.smooth_height).smul
        ((hι.comp_contMDiffOn D.isCollar.smooth_proj).prodMk_space
          (hs.contMDiff.comp_contMDiffOn D.isCollar.smooth_height))).contMDiffAt
            (hco.isOpen_range.mem_nhds hy)
    · refine (contMDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin n) × ℝ))).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hK'.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h))
          fun z hz => ?_)
      by_cases hzc : z ∈ range D.collar
      · obtain ⟨q, rfl⟩ := hzc
        simp only [jm, if_pos (mem_range_self q), D.isCollar.height_apply]
        rw [hψ0 _ (hsm _ (le_of_not_ge fun h => hz ⟨q, h, rfl⟩)), zero_smul]
      · simp only [jm, if_neg hzc]
  have heq : ∀ x, jm id (Θ x) = jm σ x := fun x => by
    by_cases hx : x ∈ range D.collar
    · simp only [jm, if_pos hx, if_pos ((hrng x).2 hx), (hτ x hx).1, (hτ x hx).2, id]
    · simp only [jm, if_neg hx, if_neg (mt (hrng x).1 hx)]
  have hjeq : ∀ p : manifoldBoundary 3 M × Ico (0 : ℝ) 1, (p.2 : ℝ) < b →
      jm id =ᶠ[𝓝 (D.collar p)] P := fun p hp => by
    filter_upwards [(hco.isOpenMap _ ((isOpen_Iio (a := b)).preimage
      (continuous_subtype_val.comp continuous_snd))).mem_nhds ⟨p, hp, rfl⟩] with z hz
    obtain ⟨q, hq, rfl⟩ := hz
    have h1 : ψ (D.height (D.collar q)) = 1 := by
      rw [D.isCollar.height_apply]
      exact hψ1 _ (le_of_lt hq)
    simp only [jm, if_pos (mem_range_self q), id, h1, one_smul]
    rfl
  have hsmooth : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ Θ := fun x => by
    by_cases hx : x ∈ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
    · obtain ⟨q, hq, rfl⟩ := hx
      refine Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv
        (hj id contDiff_id fun t ht => ht) (hj σ hσ fun t ht =>
          ht.trans (hσb t ((hb.1.trans hb.2.1).le.trans ht)).ge) hcont heq ?_
      rw [hΘc, (hjeq (q.1, ⟨σ q.2, hmem q.2⟩) ((hle _ hq).trans_lt hb.1)).mfderiv_eq]
      exact hPd _ (mem_range_self _)
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy => hfix y hy)
  have hder : ∀ x ∈ range D.collar, ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (Θ x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) Θ x v) =
        (deriv σ (D.height x) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x v) : ℝ) ∧
      mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj (Θ x) (mfderiv (𝓡∂ 3) (𝓡∂ 3) Θ x v) =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj x v := fun x hx v => by
    have hn := hco.isOpen_range.mem_nhds hx
    have hn' := hco.isOpen_range.mem_nhds ((hrng x).2 hx)
    have hΘd := (hsmooth x).mdifferentiableAt (by simp)
    have h1 := ((D.isCollar.smooth_height.contMDiffAt hn').mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x hΘd.hasMFDerivAt
    have h2 := (((hσ.differentiable (by simp)) (D.height x)).hasDerivAt.hasFDerivAt.hasMFDerivAt
      ).comp x ((D.isCollar.smooth_height.contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := ((D.isCollar.smooth_proj.contMDiffAt hn').mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x hΘd.hasMFDerivAt
    have h4 := ((D.isCollar.smooth_proj.contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
    have e1 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq
      (eventuallyEq_of_mem hn fun z hz => (hτ z hz).1))
    have e2 := hasMFDerivAt_unique h3 (h4.congr_of_eventuallyEq
      (eventuallyEq_of_mem hn fun z hz => (hτ z hz).2))
    refine ⟨(DFunLike.congr_fun e1 v).trans ?_, DFunLike.congr_fun e2 v⟩
    show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x v) • deriv σ (D.height x) = _
    exact mul_comm _ _
  have hlev : ∀ q : manifoldBoundary 3 M × Ico (0 : ℝ) 1, (q.2 : ℝ) ≤ D.depth →
      (D.collar q ∈ range D.slab ↔ (q.1 : M) ∈ range D.slab) ∧
      ((q.1 : M) ∈ range D.slab → D.level (D.collar q) = D.level q.1) := fun q hq =>
    ⟨D.collar_mem_slab q hq, fun h => by
      have := (D.level_proj q hq h).self_of_nhds
      rw [D.isCollar.proj_apply] at this
      exact this.symm⟩
  refine ⟨Θ, hsmooth, fun x => ?_, hcont.isClosedEmbedding hinj, ?_, fun a => ?_, hfix,
    fun x => ?_, fun x hx => ?_, fun x hx => (hτ x hx).2, fun x hx v hv => ?_⟩
  · refine (injective_iff_map_eq_zero (mfderiv (𝓡∂ 3) (𝓡∂ 3) Θ x)).2 fun v hv => ?_
    by_cases hx : x ∈ range D.collar
    · obtain ⟨h1, h2⟩ := hder x hx v
      rw [hv] at h1 h2
      refine D.isCollar.injective_mfderiv x hx v (h2.symm.trans (map_zero _)) ?_
      exact (mul_eq_zero.1 (h1.symm.trans (map_zero _))).resolve_left (hσd _).ne'
    · rw [(eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h))
        fun y hy => hfix y hy : Θ =ᶠ[𝓝 x] id).mfderiv_eq, mfderiv_id] at hv
      exact hv
  · ext y
    constructor
    · rintro ⟨z, rfl⟩ ⟨q, hq, hqz⟩
      obtain ⟨p, rfl⟩ : z ∈ range D.collar := (hrng z).1 ⟨q, hqz⟩
      rw [hΘc] at hqz
      obtain rfl := hco.injective hqz
      exact (hσ0.symm.trans_le (hmono.monotone p.2.2.1)).not_gt hq
    · intro hy
      by_cases h : y ∈ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
      · obtain ⟨q, hq, rfl⟩ := h
        have hdq : d ≤ q.2 := le_of_not_gt fun h => hy ⟨q, h, rfl⟩
        obtain ⟨t, ht, htq⟩ := intermediate_value_Icc D.depth_pos.le hσ.continuous.continuousOn
          (show (q.2 : ℝ) ∈ Icc (σ 0) (σ D.depth) from
            ⟨hσ0.trans_le hdq, hq.trans_eq (hσb _ le_rfl).symm⟩)
        exact ⟨D.collar (q.1, ⟨t, ht.1, ht.2.trans_lt hT⟩), (hΘc _).trans
          (congrArg D.collar (Prod.ext rfl (Subtype.ext htq)))⟩
      · exact ⟨y, hfix y h⟩
  · constructor
    · rintro ⟨q, hq, hqa⟩
      obtain ⟨p, rfl⟩ : a ∈ range D.collar := (hrng a).1 ⟨q, hqa⟩
      rw [hΘc] at hqa
      obtain rfl := hco.injective hqa
      have h0 : (p.2 : ℝ) = 0 := hmono.injective ((show σ p.2 = d from hq).trans hσ0.symm)
      obtain ⟨p₁, p₂⟩ := p
      obtain rfl : p₂ = ⟨0, by simp⟩ := Subtype.ext h0
      rw [D.isCollar.apply_zero]
      exact p₁.2
    · intro ha
      refine ⟨(⟨a, ha⟩, ⟨σ 0, hmem ⟨0, by simp⟩⟩), hσ0, ?_⟩
      rw [← hΘc (⟨a, ha⟩, ⟨0, by simp⟩), D.isCollar.apply_zero]
  · by_cases h : x ∈ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
    · obtain ⟨q, hq, rfl⟩ := h
      rw [hΘc, (hlev q hq).1, (hlev (q.1, ⟨σ q.2, hmem q.2⟩) (hle _ hq)).1]
    · rw [hfix x h]
  · by_cases h : x ∈ D.collar '' {q | (q.2 : ℝ) ≤ D.depth}
    · obtain ⟨q, hq, rfl⟩ := h
      have hb := (hlev q hq).1.1 hx
      rw [hΘc, (hlev q hq).2 hb, (hlev (q.1, ⟨σ q.2, hmem q.2⟩) (hle _ hq)).2 hb]
    · rw [hfix x h]
  · rw [(hder x hx v).1] at hv
    exact (mul_eq_zero.1 hv).resolve_left (hσd _).ne'

end CutFrame

end Canon

end
