/-
Smoothing a banded disc of a compact side.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothEnds
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.TopManifold.CollarAgree
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.CollarBand
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RimmedDiscs

/-!
# Banded discs of a compact side

A disc with a band in a compact side of a three-manifold, the rim in the edge, is carried to the
disc of a meridian chart by a homeomorphism of the side that keeps each component of the edge in
its component. Near the edge the band becomes a product in a smooth collar, the product of a band
of circles smoothed by an isotopy of the edge; continued across the edge it is an open embedding
into the manifold, which is smoothed away from the edge.

Route: collar slides, smoothing of bands in surfaces and of homeomorphisms of three-manifolds; no
uniqueness of smooth structures is cited.

## Main results

* `Manifold3.Hyperbolisation.exists_meridianChart_of_band`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

/-- The direction, the height and twice the distance to the unit circle are coordinates off the
axis. -/
theorem isLocalDiffeomorphAt_dir_shift {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℂ × ℝ => ((PlanarDomain.dir p.1, p.2), 2 * (1 - ‖p.1‖))) p := by
  have := finrank_real_complex_fact'
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (ℂ × ℝ)
      ((Circle × ℝ) × ℝ) ∞ :=
    { toFun := fun p => ((PlanarDomain.dir p.1, p.2), 2 * (1 - ‖p.1‖))
      invFun := fun u => (((1 - u.2 / 2 : ℝ) : ℂ) * (u.1.1 : ℂ), u.1.2)
      source := {p | p.1 ≠ 0}
      target := {u | u.2 < 2}
      map_source' := fun p (hp : p.1 ≠ 0) => by
        show 2 * (1 - ‖p.1‖) < 2
        linarith [norm_pos_iff.2 hp]
      map_target' := fun u (hu : u.2 < 2) => mul_ne_zero
        (Complex.ofReal_ne_zero.2 (by linarith : (1 - u.2 / 2 : ℝ) ≠ 0)) u.1.1.coe_ne_zero
      left_inv' := fun p (hp : p.1 ≠ 0) => Prod.ext (by
        show ((1 - 2 * (1 - ‖p.1‖) / 2 : ℝ) : ℂ) * (PlanarDomain.dir p.1 : ℂ) = p.1
        rw [show 1 - 2 * (1 - ‖p.1‖) / 2 = ‖p.1‖ by ring]
        exact PlanarDomain.norm_mul_dir hp) rfl
      right_inv' := fun u (hu : u.2 < 2) => Prod.ext (Prod.ext
        (PlanarDomain.dir_mul_coe (by linarith) _) rfl) (by
        show 2 * (1 - ‖((1 - u.2 / 2 : ℝ) : ℂ) * (u.1.1 : ℂ)‖) = u.2
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
        ring)
      open_source := isOpen_ne.preimage continuous_fst
      open_target := isOpen_lt continuous_snd continuous_const
      contMDiffOn_toFun := fun p (hp : p.1 ≠ 0) => by
        have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 1) ∞ (fun p => PlanarDomain.dir p.1) p :=
          (PlanarDomain.contMDiffAt_dir hp).comp p contDiff_fst.contMDiff.contMDiffAt
        have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => 2 * (1 - ‖p.1‖)) p :=
          contDiffAt_const.mul (contDiffAt_const.sub ((contDiffAt_norm ℝ hp).comp p contDiffAt_fst))
        exact ((h1.prodMk contDiff_snd.contMDiff.contMDiffAt).prodMk
          h2.contMDiffAt).contMDiffWithinAt
      contMDiffOn_invFun := by
        have hmul : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ × ℂ => z.1 * z.2 :=
          (contDiff_fst.mul contDiff_snd).contMDiff
        have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => ((1 - t / 2 : ℝ) : ℂ) :=
          (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.sub (contDiff_id.div_const 2))).contMDiff
        exact ((hmul.comp ((h1.comp contMDiff_snd).prodMk_space
          ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_fst.comp contMDiff_fst)))
          ).prodMk_space (contMDiff_snd.comp contMDiff_fst)).contMDiffOn }
  exact ⟨Φ, hp, fun q _ => rfl⟩

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

open Classical in
/-- Near the edge the band of a disc is made, by a homeomorphism of the side, a product in a smooth
collar over a smoothed band of circles, defined on both sides of the edge. -/
theorem exists_homeomorph_band_product (oN : Canon.ManifoldOrientation (𝓡 3) N) {k : N → ℝ}
    (hk : Canon.Chartwise.IsCompactSide k) {q : closedBall (0 : ℂ) 1 × ℝ → {x // 0 ≤ k x}}
    (hq : IsOpenEmbedding q) (hrim : ∀ p, k (q p) = 0 ↔ ‖(p.1 : ℂ)‖ = 1) :
    ∃ (Ψ : {x // 0 ≤ k x} ≃ₜ {x // 0 ≤ k x}) (δ : ℝ) (b : (Circle × ℝ) × ℝ → N),
      (0 < δ ∧ δ ≤ 1) ∧ IsOpenEmbedding b ∧
      (∀ u, (0 < k (b u) ↔ 0 < u.2) ∧ (k (b u) = 0 ↔ u.2 = 0)) ∧
      (∀ u, |u.1.2| ≤ 1 →
        IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ b u) ∧
      (∀ x : {x // 0 ≤ k x}, k (Ψ x : N) = 0 ↔ k (x : N) = 0) ∧
      (∀ x : {x // 0 ≤ k x}, k (x : N) = 0 → Ψ x ∈ connectedComponent x) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), |t| ≤ 1 → 2 * (1 - ‖(z : ℂ)‖) ≤ δ →
        (Ψ (q (z, t)) : N) = b ((PlanarDomain.dir z, t), 2 * (1 - ‖(z : ℂ)‖)) := by
  obtain ⟨g, hg, hg0, ⟨m⟩⟩ := hk.exists_levelModel oN
  have : CompactSpace {x // 0 ≤ k x} := isCompact_iff_compactSpace.1 hk.isCompact
  have hnn : ∀ s t, 0 ≤ k (m.collar (s, t)) ↔ 0 ≤ t := fun s t => by
    rw [← hg, le_iff_lt_or_eq, le_iff_lt_or_eq, m.pos_iff, eq_comm, m.zero_iff]
    exact or_congr_right eq_comm
  have hz0 : ∀ s t, k (m.collar (s, t)) = 0 ↔ t = 0 := fun s t => (hg0 _).symm.trans (m.zero_iff s t)
  have hp0 : ∀ s t, 0 < k (m.collar (s, t)) ↔ 0 < t := fun s t => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hnn, ne_comm, Ne, hz0, ne_comm]
  -- the collar of the side
  let j : EuclideanHalfSpace 1 × m.surface.carrier ≃ₜ (m.collar ⁻¹' {x | 0 ≤ k x}) :=
    { toFun := fun p => ⟨(p.2, Manifold.halfLineCoord p.1),
        (hnn _ _).2 (Manifold.halfLineCoord_nonneg _)⟩
      invFun := fun w => (Manifold.halfLineMk w.1.2, w.1.1)
      left_inv := fun p => by simp
      right_inv := fun w => Subtype.ext (Prod.ext rfl
        (Manifold.halfLineCoord_mk_of_nonneg ((hnn w.1.1 w.1.2).1 w.2)))
      continuous_toFun := (continuous_snd.prodMk
        (Manifold.continuous_halfLineCoord.comp continuous_fst)).subtype_mk _
      continuous_invFun := (Manifold.continuous_halfLineMk.comp
        (continuous_snd.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp continuous_subtype_val) }
  let cX : EuclideanHalfSpace 1 × m.surface.carrier → {x // 0 ≤ k x} := fun p =>
    ⟨m.collar (p.2, Manifold.halfLineCoord p.1), (hnn _ _).2 (Manifold.halfLineCoord_nonneg _)⟩
  have hcX : IsOpenEmbedding cX :=
    (m.isOpenEmbedding.restrictPreimage {x | 0 ≤ k x}).comp j.isOpenEmbedding
  set Y : Set {x // 0 ≤ k x} := {x | k x = 0} with hY
  have hcXY : ∀ r s, cX (r, s) ∈ Y ↔ Manifold.halfLineCoord r = 0 := fun r s => hz0 _ _
  let σ₀ : m.surface.carrier → {x // 0 ≤ k x} := fun s => cX (Manifold.halfLineMk 0, s)
  have hσ₀ : IsEmbedding σ₀ := hcX.isEmbedding.comp (isEmbedding_prodMkRight _)
  have hσY : range σ₀ = Y := by
    refine Subset.antisymm (range_subset_iff.2 fun s => (hcXY _ _).2 (by simp)) fun x hx => ?_
    obtain ⟨⟨s, t⟩, hst⟩ := m.zeros_subset ((hg0 x).2 hx)
    have ht : t = 0 := (hz0 s t).1 (hst.symm ▸ hx)
    exact ⟨s, Subtype.ext (by simp [σ₀, cX, ← hst, ht])⟩
  let σ : Y ≃ₜ m.surface.carrier :=
    (hσ₀.toHomeomorph.trans (Homeomorph.setCongr hσY)).symm
  have hσ : ∀ y : Y, cX (Manifold.halfLineMk 0, σ y) = y := fun y =>
    congrArg Subtype.val (σ.symm_apply_apply y)
  have hσ' : ∀ s (hs : σ₀ s ∈ Y), σ ⟨σ₀ s, hs⟩ = s := fun s hs =>
    hσ₀.injective (hσ ⟨σ₀ s, hs⟩)
  let c : {x // 0 ≤ k x} × ℝ → {x // 0 ≤ k x} := fun p =>
    if hp : p.1 ∈ Y then cX (Manifold.halfLineMk p.2, σ ⟨p.1, hp⟩) else p.1
  have hcc : ∀ y (hy : y ∈ Y) r, c (y, r) = cX (Manifold.halfLineMk r, σ ⟨y, hy⟩) :=
    fun y hy r => dif_pos hy
  have hYc : IsCompact Y :=
    (isClosed_eq (hk.contMDiff.continuous.comp continuous_subtype_val) continuous_const).isCompact
  have hcol : TopManifold.IsCollarChart Y Y univ
      (cX '' {p | Manifold.halfLineCoord p.1 < 1}) c := by
    refine ⟨hYc, subset_rfl, fun y hy => hy.1, ?_, ?_, fun y hy => ?_, fun y hy r hr hrY => ?_,
      hcX.isOpenMap _ (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const), fun x => ⟨?_, ?_⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hcX.continuous.comp ((Manifold.continuous_halfLineMk.comp
        (continuous_snd.comp continuous_subtype_val)).prodMk
          (σ.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk
            fun w => w.2.1)))).congr fun w => (hcc _ w.2.1 _).symm
    · rintro ⟨y, r⟩ ⟨hy, hr⟩ ⟨y', r'⟩ ⟨hy', hr'⟩ he
      rw [hcc y hy, hcc y' hy'] at he
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (hcX.injective he)
      have h3 := congrArg Manifold.halfLineCoord h1
      rw [Manifold.halfLineCoord_mk_of_nonneg hr.1,
        Manifold.halfLineCoord_mk_of_nonneg hr'.1] at h3
      exact Prod.ext (congrArg Subtype.val (σ.injective h2)) h3
    · rw [hcc y hy, hσ ⟨y, hy⟩]
    · rw [hcc y hy, hcXY, Manifold.halfLineCoord_mk_of_nonneg hr.1] at hrY
      exact hrY
    · rintro ⟨⟨r, s⟩, hr, rfl⟩
      refine ⟨σ₀ s, ⟨hσY ▸ mem_range_self s, trivial⟩, Manifold.halfLineCoord r,
        ⟨Manifold.halfLineCoord_nonneg r, hr⟩, ?_⟩
      rw [hcc _ (hσY ▸ mem_range_self s), hσ', Manifold.halfLineMk_coord]
    · rintro ⟨y, ⟨hy, -⟩, r, hr, rfl⟩
      exact ⟨(Manifold.halfLineMk r, σ ⟨y, hy⟩),
        by rw [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg hr.1]; exact hr.2,
        (hcc y hy r).symm⟩
  -- the chart along the rim given by the band
  let shrink : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 := fun p =>
    ⟨((max 0 (min 1 (1 - p.2 / 2)) : ℝ) : ℂ) * p.1, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_max_left _ _)]
      exact mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (norm_nonneg _)
        (mem_closedBall_zero_iff.1 p.1.2)⟩
  have hshrinkc : Continuous shrink := Continuous.subtype_mk ((Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_snd.div_const 2))))).mul
        (continuous_subtype_val.comp continuous_fst)) _
  have hshrink : ∀ w r, r ∈ Icc (0 : ℝ) 1 →
      (shrink (w, r) : ℂ) = ((1 - r / 2 : ℝ) : ℂ) * w := fun w r hr => by
    show ((max 0 (min 1 (1 - r / 2)) : ℝ) : ℂ) * (w : ℂ) = _
    rw [min_eq_right (by linarith [hr.1]), max_eq_right (by linarith [hr.2])]
  let π : range q ≃ₜ closedBall (0 : ℂ) 1 × ℝ := hq.isEmbedding.toHomeomorph.symm
  have hπ : ∀ p (hp : q p ∈ range q), π ⟨q p, hp⟩ = p := fun p hp =>
    hq.isEmbedding.toHomeomorph.symm_apply_apply p
  let c₁ : {x // 0 ≤ k x} × ℝ → {x // 0 ≤ k x} := fun p =>
    if hp : p.1 ∈ range q then q (shrink ((π ⟨p.1, hp⟩).1, p.2), (π ⟨p.1, hp⟩).2) else p.1
  have hc₁ : ∀ w t r, c₁ (q (w, t), r) = q (shrink (w, r), t) := fun w t r => by
    simp only [c₁, dif_pos (mem_range_self (w, t)), hπ]
  set S : ℝ → Set (closedBall (0 : ℂ) 1 × ℝ) := fun a => {p | ‖(p.1 : ℂ)‖ = 1 ∧ |p.2| ≤ a}
    with hS
  have hSc : ∀ a, IsCompact (S a) := fun a => by
    have h1 : IsCompact {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ = 1} :=
      (isClosed_eq (continuous_subtype_val.norm) continuous_const).isCompact
    convert h1.prod (isCompact_Icc (a := -a) (b := a)) using 1
    ext p
    simp [S, abs_le]
  have hSY : ∀ a, q '' S a ⊆ Y := by
    rintro a _ ⟨p, hp, rfl⟩
    exact (hrim p).2 hp.1
  have hband : TopManifold.IsCollarChart Y (q '' S 2) (q '' {p | |p.2| < 2})
      (q '' {p | 1 / 2 < ‖(p.1 : ℂ)‖ ∧ |p.2| < 2}) c₁ := by
    refine ⟨(hSc 2).image hq.continuous, hSY 2, ?_, ?_, ?_, ?_, ?_,
      hq.isOpenMap _ ((isOpen_lt continuous_const
        (continuous_subtype_val.comp continuous_fst).norm).inter
          (isOpen_lt continuous_snd.abs continuous_const)), fun x => ⟨?_, ?_⟩⟩
    · rintro _ ⟨hy, p, hp, rfl⟩
      exact ⟨p, ⟨(hrim p).1 hy, le_of_lt hp⟩, rfl⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hmem : ∀ w : ((q '' S 2) ×ˢ Icc (0 : ℝ) 1 : Set _), (w : _ × ℝ).1 ∈ range q :=
        fun w => image_subset_range _ _ w.2.1
      have hπc : Continuous fun w : ((q '' S 2) ×ˢ Icc (0 : ℝ) 1 : Set _) =>
          π ⟨(w : _ × ℝ).1, hmem w⟩ :=
        π.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk hmem)
      refine (hq.continuous.comp ((hshrinkc.comp ((continuous_fst.comp hπc).prodMk
        (continuous_snd.comp continuous_subtype_val))).prodMk
          (continuous_snd.comp hπc))).congr fun w => ?_
      simp only [c₁, Function.comp_apply, domRestrict_apply, dif_pos (hmem w)]
    · rintro ⟨_, r⟩ ⟨⟨⟨w, t⟩, hw, rfl⟩, hr⟩ ⟨_, r'⟩ ⟨⟨⟨w', t'⟩, hw', rfl⟩, hr'⟩ he
      rw [hc₁, hc₁] at he
      obtain ⟨h1, rfl⟩ := Prod.mk_inj.1 (hq.injective he)
      have h2 := congrArg Subtype.val h1
      rw [hshrink _ _ hr, hshrink _ _ hr'] at h2
      have h3 := congrArg norm h2
      rw [norm_mul, norm_mul, hw.1, hw'.1, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r / 2),
        Real.norm_of_nonneg (by linarith [hr'.2] : (0 : ℝ) ≤ 1 - r' / 2)] at h3
      obtain rfl : r = r' := by linarith
      have hne : ((1 - r / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by linarith [hr.2] : (1 - r / 2 : ℝ) ≠ 0)
      rw [Subtype.ext (mul_left_cancel₀ hne h2) (a1 := w) (a2 := w')]
    · rintro _ ⟨⟨w, t⟩, -, rfl⟩
      rw [hc₁]
      congr
      refine Subtype.ext ?_
      rw [hshrink _ _ ⟨le_rfl, zero_le_one⟩]
      simp
    · rintro _ ⟨⟨w, t⟩, hw, rfl⟩ r hr hrY
      rw [hc₁] at hrY
      have h1 := (hrim _).1 hrY
      rw [hshrink _ _ hr, norm_mul, hw.1, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r / 2)] at h1
      linarith
    · rintro ⟨⟨⟨z, hz⟩, t⟩, ⟨hz2, ht⟩, rfl⟩
      have hz0' : z ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) hz2)
      have hr : 2 * (1 - ‖z‖) ∈ Ico (0 : ℝ) 1 := by
        have := mem_closedBall_zero_iff.1 hz
        constructor <;> linarith [show (1 : ℝ) / 2 < ‖z‖ from hz2]
      let w : closedBall (0 : ℂ) 1 := ⟨PlanarDomain.dir z, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
      refine ⟨q (w, t), ⟨⟨(w, t), ⟨Circle.norm_coe _, ht.le⟩, rfl⟩, ⟨(w, t), ht, rfl⟩⟩,
        2 * (1 - ‖z‖), hr, ?_⟩
      rw [hc₁]
      congr
      refine Subtype.ext ?_
      rw [hshrink _ _ ⟨hr.1, hr.2.le⟩, show 1 - 2 * (1 - ‖z‖) / 2 = ‖z‖ by ring]
      exact PlanarDomain.norm_mul_dir hz0'
    · rintro ⟨_, ⟨⟨⟨w, t⟩, hw, rfl⟩, p, hp, he⟩, r, hr, rfl⟩
      obtain rfl := hq.injective he
      refine ⟨(shrink (w, r), t), ⟨?_, hp⟩, (hc₁ w t r).symm⟩
      show 1 / 2 < ‖(shrink (w, r) : ℂ)‖
      rw [hshrink _ _ ⟨hr.1, hr.2.le⟩, norm_mul, hw.1, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.2] : (0 : ℝ) ≤ 1 - r / 2)]
      linarith [hr.2]
  obtain ⟨h, δ, hδ, hδ1, hfix, hagree⟩ := hband.exists_homeomorph_eq_collar hcol
    (hq.isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const))
    ((hSc 1).image hq.continuous) (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨(hrim p).2 hp.1, p, lt_of_le_of_lt hp.2 one_lt_two, rfl⟩)
  -- the band of circles in the surface, and its smoothing
  let ι : Circle → closedBall (0 : ℂ) 1 := fun w => ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩
  have hιY : ∀ u : Circle × ℝ, q (ι u.1, u.2) ∈ Y := fun u =>
    (hrim _).2 (Circle.norm_coe u.1)
  let e' : Circle × ℝ → m.surface.carrier := fun u => σ ⟨q (ι u.1, u.2), hιY u⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.codRestrict _ _
  have he' : IsOpenEmbedding e' := by
    refine σ.isOpenEmbedding.comp ⟨(hq.isEmbedding.comp
      (hι.prodMap IsEmbedding.id)).codRestrict Y hιY, ?_⟩
    rw [show (range fun u : Circle × ℝ => (⟨q (ι u.1, u.2), hιY u⟩ : Y)) =
        Subtype.val ⁻¹' range q from ext fun y => ⟨
      fun ⟨u, hu⟩ => ⟨(ι u.1, u.2), congrArg Subtype.val hu⟩, fun ⟨p, hp⟩ =>
        ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 ((hrim p).1 (hp ▸ y.2))⟩, p.2), Subtype.ext hp⟩⟩]
    exact hq.isOpen_range.preimage continuous_subtype_val
  obtain ⟨H, hH, hHb, hH0, -, hHr⟩ := exists_isotopy_regular_band he' 1
  obtain ⟨G, -, hG⟩ := exists_isotopicToId_collarShift hcX hH hHb hH0
  have hGY : ∀ s, G (σ₀ s) = σ₀ (H 1 s) := fun s => hG _ s (by simp)
  have hb : IsHomeomorph (H 1) := isHomeomorph_iff_continuous_bijective.2
    ⟨hH.comp (continuous_const.prodMk continuous_id), hHb 1⟩
  refine ⟨h.trans G, δ, fun u => m.collar (H 1 (e' u.1), u.2), ⟨hδ, hδ1⟩,
    m.isOpenEmbedding.comp ((hb.isOpenEmbedding.comp he').prodMap IsOpenEmbedding.id),
    fun u => ⟨hp0 _ _, hz0 _ _⟩, fun u hu => ?_, fun x => ?_, fun x hx => ?_,
    fun z t ht hz => ?_⟩
  · exact ((hHr u.1 ⟨trivial, abs_le.1 hu⟩).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph u.2)).comp (K := 𝓡 3) (P := N)
        (m.isLocalDiffeomorph _)
  · show G (h x) ∈ Y ↔ x ∈ Y
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := hσY.superset hx
      obtain ⟨s', rfl⟩ := (hHb 1).2 s
      rw [← hGY] at hs
      have hs' : h x = σ₀ s' := G.injective hs.symm
      have hmem : σ₀ s' ∈ Y := hσY ▸ mem_range_self s'
      have hxs : x = σ₀ s' := h.injective (hs'.trans (hfix _ hmem).symm)
      exact hxs ▸ hmem
    · intro hx
      rw [hfix x hx]
      obtain ⟨s, rfl⟩ := hσY.superset hx
      rw [hGY]
      exact hσY ▸ mem_range_self _
  · show G (h x) ∈ connectedComponent x
    rw [hfix x hx]
    obtain ⟨s, rfl⟩ := hσY.superset (show x ∈ Y from hx)
    rw [hGY]
    have hpath : Continuous fun a : unitInterval => σ₀ (H a s) :=
      hσ₀.continuous.comp (hH.comp (continuous_id.prodMk continuous_const))
    exact (isPreconnected_range hpath).subset_connectedComponent ⟨0, congrArg σ₀ (hH0 s)⟩ ⟨1, rfl⟩
  · have hn := mem_closedBall_zero_iff.1 z.2
    have hr : 2 * (1 - ‖(z : ℂ)‖) ∈ Icc (0 : ℝ) δ := ⟨by linarith, hz⟩
    have hz0' : (z : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
    set y := q (ι (PlanarDomain.dir z), t) with hy
    have hq1 : q (z, t) = c₁ (y, 2 * (1 - ‖(z : ℂ)‖)) := by
      rw [hy, hc₁]
      congr
      refine Subtype.ext ?_
      rw [hshrink _ _ ⟨hr.1, hr.2.trans hδ1⟩, show 1 - 2 * (1 - ‖(z : ℂ)‖) / 2 = ‖(z : ℂ)‖ by ring]
      exact (PlanarDomain.norm_mul_dir hz0').symm
    have hyY : y ∈ Y := hιY (PlanarDomain.dir z, t)
    show (G (h (q (z, t))) : N) = _
    rw [hq1, hagree y ⟨_, ⟨Circle.norm_coe _, ht⟩, rfl⟩ _ hr, hcc y hyY,
      hG _ _ (by rw [Manifold.halfLineCoord_mk_of_nonneg hr.1]; exact hr.2.trans hδ1)]
    show m.collar (_, Manifold.halfLineCoord (Manifold.halfLineMk _)) = _
    rw [Manifold.halfLineCoord_mk_of_nonneg hr.1]

/-- **Smoothing a banded disc.** A disc with a band in a compact side, the rim in the edge, is
carried to the disc of a meridian chart by a homeomorphism of the side that keeps the edge and
moves no point of it out of its component. -/
theorem exists_meridianChart_of_band (oN : Canon.ManifoldOrientation (𝓡 3) N) {k : N → ℝ}
    (hk : Canon.Chartwise.IsCompactSide k) {q : closedBall (0 : ℂ) 1 × ℝ → {x // 0 ≤ k x}}
    (hq : IsOpenEmbedding q) (hrim : ∀ p, k (q p) = 0 ↔ ‖(p.1 : ℂ)‖ = 1) :
    ∃ (Φ : {x // 0 ≤ k x} ≃ₜ {x // 0 ≤ k x}) (e : OpenPartialHomeomorph (ℂ × ℝ) N),
      Canon.Chartwise.IsMeridianChart k e ∧
      (∀ x : {x // 0 ≤ k x}, k (x : N) = 0 → Φ x ∈ connectedComponent x) ∧
      ∀ z : closedBall (0 : ℂ) 1, (Φ (q (z, 0)) : N) = e ((z : ℂ), (0 : ℝ)) := by
  classical
  obtain ⟨Ψ, δ, b, ⟨hδ, hδ1⟩, hb, hbk, hbr, hΨk, hΨc, hΨb⟩ :=
    exists_homeomorph_band_product oN hk hq hrim
  have : Nonempty N := ⟨b ((1, 0), 0)⟩
  set pol : ℂ × ℝ → (Circle × ℝ) × ℝ := fun p => ((PlanarDomain.dir p.1, p.2), 2 * (1 - ‖p.1‖))
  -- the band continued across the edge
  let ψ : ℂ × ℝ → N := fun p =>
    if hp : ‖p.1‖ ≤ 1 then Ψ (q (⟨p.1, mem_closedBall_zero_iff.2 hp⟩, p.2)) else b (pol p)
  have hin : ∀ (z : closedBall (0 : ℂ) 1) t, ψ ((z : ℂ), t) = Ψ (q (z, t)) := fun z t =>
    dif_pos (mem_closedBall_zero_iff.1 z.2)
  set ε := δ / 2 with hε
  have hout : ∀ p : ℂ × ℝ, |p.2| ≤ 1 → 1 - ε ≤ ‖p.1‖ → ψ p = b (pol p) := fun p ht hn => by
    rcases le_or_gt ‖p.1‖ 1 with h1 | h1
    · rw [show ψ p = _ from dif_pos h1]
      exact hΨb _ _ ht (by show 2 * (1 - ‖p.1‖) ≤ δ; linarith)
    · exact dif_neg (not_le.2 h1)
  have hsign : ∀ p : ℂ × ℝ, (0 < k (ψ p) ↔ ‖p.1‖ < 1) ∧ (k (ψ p) = 0 ↔ ‖p.1‖ = 1) := fun p => by
    rcases le_or_gt ‖p.1‖ 1 with h1 | h1
    · have h2 := (hΨk (q (⟨p.1, mem_closedBall_zero_iff.2 h1⟩, p.2))).trans (hrim _)
      rw [show ψ p = _ from dif_pos h1]
      refine ⟨⟨fun h => lt_of_le_of_ne h1 fun h3 => h.ne' (h2.2 h3), fun h => ?_⟩, h2⟩
      exact lt_of_le_of_ne (Ψ _).2 fun h3 => h.ne (h2.1 h3.symm)
    · rw [show ψ p = _ from dif_neg (not_le.2 h1)]
      have h2 : 2 * (1 - ‖p.1‖) < 0 := by linarith
      exact ⟨(hbk _).1.trans (iff_of_false (not_lt.2 h2.le) (not_lt.2 h1.le)),
        (hbk _).2.trans (iff_of_false h2.ne h1.ne')⟩
  -- it is an open embedding
  let Ω : TopologicalSpace.Opens (ℂ × ℝ) :=
    ⟨ball 0 (1 + ε) ×ˢ Ioo (-1) 1, isOpen_ball.prod isOpen_Ioo⟩
  have hΩt : ∀ p : ℂ × ℝ, p ∈ Ω → |p.2| ≤ 1 := fun p hp => abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩
  let A : Set (ℂ × ℝ) := {p | p ∈ Ω ∧ 1 - ε < ‖p.1‖}
  let Bi : Set (ℂ × ℝ) := {p | p ∈ Ω ∧ ‖p.1‖ < 1}
  have hA : IsOpen A :=
    Ω.isOpen.inter (isOpen_lt continuous_const continuous_fst.norm)
  have hBi : IsOpen Bi :=
    Ω.isOpen.inter (isOpen_lt continuous_fst.norm continuous_const)
  have hAB : ∀ p ∈ Ω, p ∈ A ∨ p ∈ Bi := fun p hp =>
    (lt_or_ge (1 - ε) ‖p.1‖).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, by linarith⟩
  have hA0 : ∀ p ∈ A, p.1 ≠ 0 := fun p hp => norm_pos_iff.1 (by linarith [hp.2])
  have hAreg : ∀ p ∈ A, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ p := fun p hp => by
    refine ((isLocalDiffeomorphAt_dir_shift (hA0 p hp)).comp (K := 𝓡 3) (P := N)
      (hbr (pol p) (hΩt p hp.1))).congr_of_eventuallyEq ?_
    filter_upwards [hA.mem_nhds hp] with p' hp'
    exact hout p' (hΩt p' hp'.1) hp'.2.le
  have hcont : ContinuousOn ψ Ω := fun p hp => by
    refine ContinuousAt.continuousWithinAt ?_
    rcases hAB p hp with h | h
    · exact (hAreg p h).contMDiffAt.continuousAt
    · refine ContinuousOn.continuousAt ?_ (hBi.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (Ψ.continuous.comp (hq.continuous.comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk
          fun w => mem_closedBall_zero_iff.2 w.2.2.le).prodMk
            (continuous_snd.comp continuous_subtype_val))))).congr fun w => ?_
      have hw : ‖(w : ℂ × ℝ).1‖ ≤ 1 := w.2.2.le
      simp only [ψ, Function.comp_apply, domRestrict_apply, dif_pos hw]
  have hinj : InjOn ψ Ω := fun p hp p' hp' he => by
    rcases le_or_gt ‖p.1‖ 1 with h1 | h1 <;> rcases le_or_gt ‖p'.1‖ 1 with h2 | h2
    · rw [show ψ p = _ from dif_pos h1, show ψ p' = _ from dif_pos h2] at he
      obtain ⟨h3, h4⟩ := Prod.mk_inj.1 (hq.injective (Ψ.injective (Subtype.ext he)))
      exact Prod.ext (congrArg Subtype.val h3) h4
    · rcases h1.lt_or_eq with h | h
      · exact absurd ((hsign p').1.1 (he ▸ (hsign p).1.2 h)) (not_lt.2 h2.le)
      · exact absurd ((hsign p').2.1 (he ▸ (hsign p).2.2 h)) h2.ne'
    · rcases h2.lt_or_eq with h | h
      · exact absurd ((hsign p).1.1 (he.symm ▸ (hsign p').1.2 h)) (not_lt.2 h1.le)
      · exact absurd ((hsign p).2.1 (he.symm ▸ (hsign p').2.2 h)) h1.ne'
    · rw [show ψ p = _ from dif_neg (not_le.2 h1), show ψ p' = _ from dif_neg (not_le.2 h2)] at he
      obtain ⟨h3, h4⟩ := Prod.mk_inj.1 (hb.injective he)
      obtain ⟨h5, h6⟩ := Prod.mk_inj.1 h3
      refine Prod.ext ?_ h6
      rw [← PlanarDomain.norm_mul_dir (z := p.1) (norm_pos_iff.1 (by linarith)),
        ← PlanarDomain.norm_mul_dir (z := p'.1) (norm_pos_iff.1 (by linarith)), h5,
        show ‖p.1‖ = ‖p'.1‖ by linarith]
  have hopen : ∀ V : Set (ℂ × ℝ), IsOpen V → V ⊆ Ω → IsOpen (ψ '' V) := fun V hV hVΩ => by
    have hV' : V = (V ∩ A) ∪ (V ∩ Bi) := by
      rw [← inter_union_distrib_left]
      exact (inter_eq_left.2 fun p hp => hAB p (hVΩ hp)).symm
    rw [hV', image_union]
    refine IsOpen.union ?_ ?_
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨Φ, hpΦ, hΦ⟩ := hAreg p hp.2
      set φ := Φ.toOpenPartialHomeomorph
      refine mem_of_superset ((φ.isOpen_image_of_subset_source
        (φ.open_source.inter (hV.inter hA)) inter_subset_left).mem_nhds
          ⟨p, ⟨hpΦ, hp⟩, (hΦ hpΦ).symm⟩) ?_
      rintro _ ⟨p', ⟨hp'Φ, hp'⟩, rfl⟩
      exact ⟨p', hp', hΦ hp'Φ⟩
    · set W : Set (closedBall (0 : ℂ) 1 × ℝ) := {w | ((w.1 : ℂ), w.2) ∈ V ∩ Bi}
      have hW : IsOpen W := (hV.inter hBi).preimage
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 (Ψ.isOpenMap _ (hq.isOpenMap W hW))
      have heq : ψ '' (V ∩ Bi) = O ∩ {y | 0 < k y} := by
        refine Subset.antisymm ?_ fun y ⟨hyO, hy⟩ => ?_
        · rintro _ ⟨p, hp, rfl⟩
          refine ⟨?_, (hsign p).1.2 hp.2.2⟩
          have hz : ‖p.1‖ ≤ 1 := hp.2.2.le
          rw [show ψ p = _ from dif_pos hz]
          exact hOW.superset ⟨_, ⟨(⟨p.1, mem_closedBall_zero_iff.2 hz⟩, p.2), hp, rfl⟩, rfl⟩
        · obtain ⟨_, ⟨w, hw, rfl⟩, hwy⟩ := hOW.subset
            (show (⟨y, le_of_lt hy⟩ : {x // 0 ≤ k x}) ∈ Subtype.val ⁻¹' O from hyO)
          exact ⟨_, hw, (hin w.1 w.2).trans (congrArg Subtype.val hwy)⟩
      rw [heq]
      exact hO.inter (isOpen_lt continuous_const hk.contMDiff.continuous)
  have hemb : IsOpenEmbedding fun p : Ω => ψ p :=
    .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hcont)
      (fun p p' he => Subtype.ext (hinj p.2 p'.2 he)) fun V hV => by
        rw [show (fun p : Ω => ψ p) '' V = ψ '' (Subtype.val '' V) from (image_image ψ Subtype.val V).symm]
        exact hopen _ (Ω.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hV)
          (Subtype.coe_image_subset _ _)
  -- smoothing away from the edge
  have hpre : ∀ {a c : ℝ}, a < 1 + ε → c < 1 →
      IsCompact (Subtype.val ⁻¹' (closedBall 0 a ×ˢ Icc (-c) c) : Set Ω) := fun {a c} ha hc =>
    Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
      ((isCompact_closedBall _ _).prod isCompact_Icc) fun p hp => by
        rw [Subtype.range_coe]
        exact ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) ha),
          by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  obtain ⟨T, hT, hTreg⟩ := SeifertIsotopy.exists_isIsotopicToIdRel_regular_embedding
    (I := 𝓘(ℝ, ℂ × ℝ)) (by simp) hemb
    (C := Subtype.val ⁻¹' (closedBall 0 (1 - ε / 2) ×ˢ Icc (-(1 / 2)) (1 / 2)))
    (K := {p : Ω | 1 - ε / 2 ≤ ‖(p : ℂ × ℝ).1‖})
    (U := Subtype.val ⁻¹' (ball 0 (1 - ε / 4) ×ˢ Ioo (-(3 / 4)) (3 / 4)))
    (D := Subtype.val ⁻¹' (closedBall 0 (1 - ε / 4) ×ˢ Icc (-(3 / 4)) (3 / 4)))
    (hpre (by linarith) (by norm_num))
    (isClosed_le continuous_const (continuous_subtype_val.fst.norm))
    (fun p (hp : 1 - ε / 2 ≤ ‖(p : ℂ × ℝ).1‖) => (Ω.isLocalDiffeomorph_val p).comp (K := 𝓡 3)
      (P := N) (hAreg _ ⟨p.2, by linarith⟩))
    ((isOpen_ball.prod isOpen_Ioo).preimage continuous_subtype_val)
    (fun p hp => ⟨mem_ball_zero_iff.2
      (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) (by linarith)),
        by constructor <;> linarith [hp.2.1, hp.2.2]⟩)
    (hpre (by linarith) (by norm_num))
    (fun p hp => ⟨ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩)
  set Dimg : Set N := (fun p : Ω => ψ p) ''
    (Subtype.val ⁻¹' (closedBall 0 (1 - ε / 4) ×ˢ Icc (-(3 / 4)) (3 / 4)))
  have hTfix : ∀ y ∉ Dimg, T y = y := fun y hy => by
    obtain ⟨F, -, -, hF1, hFA⟩ := hT
    exact congrArg Prod.snd ((hF1 y).symm.trans (hFA 1 y (.inl hy)))
  have hTk : ∀ y, (0 < k (T y) ↔ 0 < k y) ∧ (k (T y) = 0 ↔ k y = 0) := fun y => by
    by_cases hy : y ∈ Dimg
    · have hpos : ∀ y ∈ Dimg, 0 < k y := by
        rintro _ ⟨p, hp, rfl⟩
        exact (hsign _).1.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) (by linarith))
      have hTy : T y ∈ Dimg := by_contra fun hn => hn ((T.injective (hTfix _ hn)).symm ▸ hy)
      exact ⟨iff_of_true (hpos _ hTy) (hpos _ hy),
        iff_of_false (hpos _ hTy).ne' (hpos _ hy).ne'⟩
    · rw [hTfix y hy]
      exact ⟨Iff.rfl, Iff.rfl⟩
  -- the chart
  let R : Set (ℂ × ℝ) := {p | p ∈ Ω ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (T ∘ ψ) p}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun p ⟨hp, Φ, hpΦ, hΦ⟩ => by
    filter_upwards [Ω.isOpen.mem_nhds hp, Φ.open_source.mem_nhds hpΦ] with p' h1 h2
    exact ⟨h1, Φ, h2, hΦ⟩
  obtain ⟨e, hes, hee⟩ := Canon.Smoothing.exists_collarChart hR
    (fun p hp p' hp' he => hinj hp.1 hp'.1 (T.injective he)) fun p hp => hp.2
  have hdisc : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), (0 : ℝ)) ∈ R := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    have hzΩ : ((z : ℂ), (0 : ℝ)) ∈ Ω :=
      ⟨mem_ball_zero_iff.2 (by linarith), by constructor <;> norm_num⟩
    refine ⟨hzΩ, (Ω.isLocalDiffeomorph_val ⟨_, hzΩ⟩).of_comp_right
      (show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ((T ∘ ψ) ∘ Subtype.val)
        (⟨_, hzΩ⟩ : Ω) from hTreg _ ?_)⟩
    rcases le_total (1 - ε / 2) ‖(z : ℂ)‖ with h | h
    · exact .inr h
    · exact .inl ⟨mem_closedBall_zero_iff.2 h, by constructor <;> norm_num⟩
  refine ⟨Ψ.trans (T.subtype fun x => ?_), e, ⟨?_, ?_, ?_, fun p _ => ?_, fun p _ => ?_⟩,
    fun x hx => ?_, fun z => ?_⟩
  · rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hTk x).1, eq_comm, ← (hTk x).2, eq_comm]
  · intro p hp
    rw [hes] at hp
    exact (hp.2.contMDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall hee)).contMDiffWithinAt
  · intro y hy
    have hp := e.map_target hy
    rw [hes] at hp
    obtain ⟨-, Φ, hpΦ, hΦ⟩ := hp
    have hy' : y = Φ (e.symm y) := by
      conv_lhs => rw [← e.right_inv hy, hee]
      exact hΦ hpΦ
    have hyΦ : y ∈ Φ.target := hy'.symm ▸ Φ.map_source hpΦ
    refine (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hyΦ)).congr_of_eventuallyEq
      ?_ |>.contMDiffWithinAt
    filter_upwards [e.open_target.mem_nhds hy, Φ.open_target.mem_nhds hyΦ,
      (e.continuousAt_symm hy).preimage_mem_nhds (Φ.open_source.mem_nhds hpΦ)] with v hv hv' hv''
    refine Φ.injOn hv'' (Φ.map_target hv') ?_
    refine Eq.trans ?_ (Φ.right_inv hv').symm
    exact (hΦ hv'').symm.trans ((hee _).symm.trans (e.right_inv hv))
  · rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    rw [hes]
    exact hdisc ⟨z, hz⟩
  · rw [hee]
    exact (hTk _).1.trans (hsign p).1
  · rw [hee]
    exact (hTk _).2.trans (hsign p).2
  · refine Eq.mp (congrArg (· ∈ connectedComponent x) (Subtype.ext ?_)) (hΨc x hx)
    refine (hTfix _ ?_).symm
    rintro ⟨p, hp, he⟩
    have h1 := (hsign p).1.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.1) (by linarith))
    rw [show ψ p = (Ψ x : N) from he] at h1
    exact h1.ne' ((hΨk x).2 hx)
  · rw [hee]
    exact congrArg T (hin z 0).symm

end Manifold3.Hyperbolisation

end
