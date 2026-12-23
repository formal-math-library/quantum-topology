/-
The inclusions into a gluing along a face are smooth, and the glued space is Hausdorff.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.FaceCollar
import Canon.Lemmas.Bordism.SeamCollars
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn

/-!
# The smooth structure and the topology of a gluing along a face

If `j₁ : A → X` and `j₂ : B → X` present `X` as `A` and `B` glued along a face through collars
(`BordismB.IsSeamGluing`), then the smooth structure of `X` is compatible with those of `A` and
`B`, and the topology of `X` is that of the pushout `A ∪_F B`.

## Main results

* `BordismB.IsFaceCollar.eventually_notMem_face`: near the face a collar meets the face only at
  height `0`.
* `BordismB.IsSeamGluing.contMDiff_left`, `BordismB.IsSeamGluing.contMDiff_right`: the two
  inclusions are smooth, at the points of the face too.
* `BordismB.IsSeamGluing.isOpen_iff`: a subset of the glued space is open exactly when its
  preimages in the two pieces are.
* `BordismB.IsSeamGluing.t2Space`: the glued space is Hausdorff.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}

/-- A local diffeomorphism at a point carries neighbourhoods of the point to neighbourhoods of
its image. -/
theorem image_mem_nhds_of_isLocalDiffeomorphAt {E₁ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] {H₁ : Type} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {P : Type} [TopologicalSpace P] [ChartedSpace H₁ P] {f : P → X} {x : P}
    (hf : IsLocalDiffeomorphAt I₁ I ∞ f x) {V : Set P} (hV : V ∈ 𝓝 x) : f '' V ∈ 𝓝 (f x) := by
  obtain ⟨Φ, hx, he⟩ := hf
  rw [he hx]
  refine mem_of_superset
    (Φ.toOpenPartialHomeomorph.image_mem_nhds hx (inter_mem hV (Φ.open_source.mem_nhds hx))) ?_
  rintro _ ⟨p, ⟨hpV, hps⟩, rfl⟩
  exact ⟨p, hpV, he hps⟩

/-- Near `{0} × F` a collar takes no value on the face at a positive height. -/
theorem IsFaceCollar.eventually_notMem_face {c : EuclideanHalfSpace 1 × F → A}
    (h : IsFaceCollar I J c) (y : F) :
    ∀ᶠ q in 𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × F),
      ∀ z, c q = c (halfLineMk 0, z) → halfLineCoord q.1 = 0 := by
  obtain ⟨M, hM, hinj⟩ := (h.isLocalDiffeomorphAt y).exists_injOn
  have hG : {z : F | ((halfLineMk 0, z) : EuclideanHalfSpace 1 × F) ∈ M} ∈ 𝓝 y :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hM
  rw [h.1.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at hG
  obtain ⟨U, hU, hUG⟩ := hG
  filter_upwards [hM, (h.isLocalDiffeomorphAt y).contMDiffAt.continuousAt.preimage_mem_nhds hU] with q hqM hqU z hz
  have hzM : ((halfLineMk 0, z) : EuclideanHalfSpace 1 × F) ∈ M :=
    hUG (show c (halfLineMk 0, z) ∈ U by rw [← hz]; exact hqU)
  rw [hinj hqM hzM hz]
  exact halfLineCoord_mk_of_nonneg le_rfl

namespace IsSeamGluing

variable [IsManifold J ∞ F] [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ X]
  [T2Space A] [T2Space B]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
  {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}

omit [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A] in
/-- A map whose composite with a collar is smooth at a point of the face is smooth there. -/
theorem contMDiffAt_of_comp_collar {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
    {c : EuclideanHalfSpace 1 × F → A} {f : A → Y} {q : EuclideanHalfSpace 1 × F}
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ c q)
    (hf : ContMDiffAt ((𝓡∂ 1).prod J) I ∞ (f ∘ c) q) : ContMDiffAt I I ∞ f (c q) := by
  have h1 : ContMDiffAt ((𝓡∂ 1).prod J) I ∞ (f ∘ c) (hc.localInverse (c q)) := by
    rw [hc.localInverse_left_inv hc.localInverse_mem_target]
    exact hf
  refine (h1.comp (c q) hc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.localInverse_eventuallyEq_right] with a ha
  exact congrArg f ha.symm

/-- **The inclusion of the first piece into a gluing is smooth**, at the points of the face
too. -/
theorem contMDiff_left (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) : ContMDiff I I ∞ j₁ := by
  intro a
  by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
  · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
    obtain rfl : t = halfLineMk 0 := halfLine_ext (ht.trans
      (halfLineCoord_mk_of_nonneg le_rfl).symm)
    have hν : ContMDiff ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) ∞
        fun q : EuclideanHalfSpace 1 × F => (-(halfLineCoord q.1), q.2) :=
      (contDiff_neg.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk
        contMDiff_snd
    have h0 : -(halfLineCoord (halfLineMk 0)) = 0 := by
      rw [halfLineCoord_mk_of_nonneg le_rfl, neg_zero]
    refine contMDiffAt_of_comp_collar (h.2.2.2.2.2.2.1.isLocalDiffeomorphAt y) ?_
    have hb : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar c₁ c₂ j₁ j₂)
        ((fun q : EuclideanHalfSpace 1 × F => (-(halfLineCoord q.1), q.2)) (halfLineMk 0, y)) := by
      show ContMDiffAt _ _ _ _ (-(halfLineCoord (halfLineMk 0)), y)
      rw [h0]
      exact (h.2.2.2.2.2.1 y).contMDiffAt
    have hbν := hb.comp (halfLineMk 0, y) hν.contMDiffAt
    exact hbν.congr_of_eventuallyEq
      (Eventually.of_forall fun q => (seamBicollar_neg_coord c₁ c₂ j₁ j₂ q).symm :
        (j₁ ∘ c₁) =ᶠ[𝓝 (halfLineMk 0, y)] _)
  · exact (h.2.2.2.1 a ha).1.contMDiffAt

/-- **The inclusion of the second piece into a gluing is smooth**, at the points of the face
too. -/
theorem contMDiff_right (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) : ContMDiff I I ∞ j₂ := by
  intro b
  by_cases hb : b ∈ c₂ '' {p | p.1.1 0 = 0}
  · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hb
    obtain rfl : t = halfLineMk 0 := halfLine_ext (ht.trans
      (halfLineCoord_mk_of_nonneg le_rfl).symm)
    have hν : ContMDiff ((𝓡∂ 1).prod J) (𝓘(ℝ, ℝ).prod J) ∞
        fun q : EuclideanHalfSpace 1 × F => (halfLineCoord q.1, q.2) :=
      (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
    refine contMDiffAt_of_comp_collar (h.2.2.2.2.2.2.2.isLocalDiffeomorphAt y) ?_
    have hb : ContMDiffAt (𝓘(ℝ, ℝ).prod J) I ∞ (seamBicollar c₁ c₂ j₁ j₂)
        ((fun q : EuclideanHalfSpace 1 × F => (halfLineCoord q.1, q.2)) (halfLineMk 0, y)) := by
      show ContMDiffAt _ _ _ _ (halfLineCoord (halfLineMk 0), y)
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact (h.2.2.2.2.2.1 y).contMDiffAt
    have hbν := hb.comp (halfLineMk 0, y) hν.contMDiffAt
    exact hbν.congr_of_eventuallyEq
      (Eventually.of_forall fun q => (h.seamBicollar_coord q).symm :
        (j₂ ∘ c₂) =ᶠ[𝓝 (halfLineMk 0, y)] _)
  · exact (h.2.2.2.2.1 b hb).1.contMDiffAt

/-- A neighbourhood of a point of the first piece off the face goes to a neighbourhood of its
image. -/
theorem image_left_mem_nhds (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) {a : A}
    (ha : a ∉ c₁ '' {p | p.1.1 0 = 0}) {V : Set A} (hV : V ∈ 𝓝 a) : j₁ '' V ∈ 𝓝 (j₁ a) :=
  image_mem_nhds_of_isLocalDiffeomorphAt (h.2.2.2.1 a ha).1 hV

/-- A neighbourhood of a point of the second piece off the face goes to a neighbourhood of its
image. -/
theorem image_right_mem_nhds (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) {b : B}
    (hb : b ∉ c₂ '' {p | p.1.1 0 = 0}) {V : Set B} (hV : V ∈ 𝓝 b) : j₂ '' V ∈ 𝓝 (j₂ b) :=
  image_mem_nhds_of_isLocalDiffeomorphAt (h.2.2.2.2.1 b hb).1 hV

/-- Neighbourhoods of a point of the face in the two pieces give a neighbourhood of the seam
point: the image under the two-sided collar of the parameters which go into them. -/
theorem image_seamBicollar_mem_nhds (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F)
    {V : Set A} (hV : V ∈ 𝓝 (c₁ (halfLineMk 0, y))) {U : Set B}
    (hU : U ∈ 𝓝 (c₂ (halfLineMk 0, y))) :
    seamBicollar c₁ c₂ j₁ j₂ '' {p | c₁ (halfLineMk (-p.1), p.2) ∈ V ∧
        c₂ (halfLineMk p.1, p.2) ∈ U ∧ ∀ z, c₂ (halfLineMk p.1, p.2) = c₂ (halfLineMk 0, z) →
          halfLineCoord (halfLineMk p.1) = 0} ∈
      𝓝 (j₁ (c₁ (halfLineMk 0, y))) := by
  have h0 : seamBicollar c₁ c₂ j₁ j₂ (0, y) = j₁ (c₁ (halfLineMk 0, y)) := by
    show (if (0 : ℝ) ≤ 0 then j₁ (c₁ (halfLineMk (-0), y)) else j₂ (c₂ (halfLineMk 0, y))) = _
    rw [if_pos le_rfl, neg_zero]
  rw [← h0]
  have hg₁ : Tendsto (fun p : ℝ × F => ((halfLineMk (-p.1), p.2) : EuclideanHalfSpace 1 × F))
      (𝓝 (0, y)) (𝓝 (halfLineMk 0, y)) := by
    have := ((continuous_halfLineMk.comp continuous_fst.neg).prodMk
      (continuous_snd (X := ℝ) (Y := F))).tendsto ((0 : ℝ), y)
    simpa using this
  have hg₂ : Tendsto (fun p : ℝ × F => ((halfLineMk p.1, p.2) : EuclideanHalfSpace 1 × F))
      (𝓝 (0, y)) (𝓝 (halfLineMk 0, y)) :=
    ((continuous_halfLineMk.comp continuous_fst).prodMk
      (continuous_snd (X := ℝ) (Y := F))).tendsto ((0 : ℝ), y)
  refine image_mem_nhds_of_isLocalDiffeomorphAt (h.2.2.2.2.2.1 y) ?_
  exact inter_mem (hg₁ ((h.2.2.2.2.2.2.1.isLocalDiffeomorphAt y).contMDiffAt.continuousAt hV))
    (inter_mem (hg₂ ((h.2.2.2.2.2.2.2.isLocalDiffeomorphAt y).contMDiffAt.continuousAt hU))
      (hg₂ (h.2.2.2.2.2.2.2.eventually_notMem_face y)))

/-- **The glued space carries the quotient topology**: a subset is open exactly when its
preimages in the two pieces are. -/
theorem isOpen_iff (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) {s : Set X} :
    IsOpen s ↔ IsOpen (j₁ ⁻¹' s) ∧ IsOpen (j₂ ⁻¹' s) := by
  refine ⟨fun hs => ⟨hs.preimage h.1.1, hs.preimage h.1.2⟩, fun ⟨hA, hB⟩ => ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases (h.2.2.1.1.symm ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
      obtain rfl : t = halfLineMk 0 := halfLine_ext (ht.trans
        (halfLineCoord_mk_of_nonneg le_rfl).symm)
      have hb : c₂ (halfLineMk 0, y) ∈ j₂ ⁻¹' s := by
        show j₂ (c₂ (halfLineMk 0, y)) ∈ s
        rw [← (h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩]
        exact hx
      refine mem_of_superset
        (h.image_seamBicollar_mem_nhds y (hA.mem_nhds hx) (hB.mem_nhds hb)) ?_
      rintro _ ⟨p, ⟨hp₁, hp₂, -⟩, rfl⟩
      unfold seamBicollar
      split_ifs
      exacts [hp₁, hp₂]
    · exact mem_of_superset (h.image_left_mem_nhds ha (hA.mem_nhds hx))
        (image_preimage_subset j₁ s)
  · by_cases hb : b ∈ c₂ '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hb
      obtain rfl : t = halfLineMk 0 := halfLine_ext (ht.trans
        (halfLineCoord_mk_of_nonneg le_rfl).symm)
      have he := (h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩
      have ha : c₁ (halfLineMk 0, y) ∈ j₁ ⁻¹' s := by
        show j₁ (c₁ (halfLineMk 0, y)) ∈ s
        rw [he]
        exact hx
      rw [← he]
      refine mem_of_superset
        (h.image_seamBicollar_mem_nhds y (hA.mem_nhds ha) (hB.mem_nhds hx)) ?_
      rintro _ ⟨p, ⟨hp₁, hp₂, -⟩, rfl⟩
      unfold seamBicollar
      split_ifs
      exacts [hp₁, hp₂]
    · exact mem_of_superset (h.image_right_mem_nhds hb (hB.mem_nhds hx))
        (image_preimage_subset j₂ s)

/-- Two points on different seam points have disjoint neighbourhoods. -/
theorem exists_disjoint_nhds_seam (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) {y y' : F}
    (hy : y ≠ y') :
    ∃ N ∈ 𝓝 (j₁ (c₁ (halfLineMk 0, y))), ∃ N' ∈ 𝓝 (j₁ (c₁ (halfLineMk 0, y'))),
      Disjoint N N' := by
  obtain ⟨V, V', hV, hV', hVV⟩ := t2_separation_nhds
    (fun e => hy (h.2.2.2.2.2.2.1.injective_face e))
  obtain ⟨U, U', hU, hU', hUU⟩ := t2_separation_nhds
    (fun e => hy (h.2.2.2.2.2.2.2.injective_face e))
  refine ⟨_, h.image_seamBicollar_mem_nhds y hV hU, _,
    h.image_seamBicollar_mem_nhds y' hV' hU', ?_⟩
  rw [disjoint_left]
  rintro x ⟨p, ⟨hp₁, hp₂, hp₃⟩, rfl⟩ ⟨p', ⟨hp₁', hp₂', hp₃'⟩, hpe⟩
  unfold seamBicollar at hpe
  split_ifs at hpe with hs' hs hs
  · exact disjoint_left.1 hVV hp₁ ((h.2.1.1 hpe) ▸ hp₁')
  · obtain ⟨z, -, hz⟩ := (h.2.2.1.2 _ _).1 hpe
    have := hp₃ z hz
    rw [halfLineCoord_mk_of_nonneg (not_le.1 hs).le] at this
    exact hs this.le
  · obtain ⟨z, -, hz⟩ := (h.2.2.1.2 _ _).1 hpe.symm
    have := hp₃' z hz
    rw [halfLineCoord_mk_of_nonneg (not_le.1 hs').le] at this
    exact hs' this.le
  · exact disjoint_left.1 hUU hp₂ ((h.2.1.2 hpe) ▸ hp₂')

/-- A seam point and a point of the first piece off the face have disjoint neighbourhoods. -/
theorem exists_disjoint_nhds_left (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) {a : A}
    (ha : a ∉ c₁ '' {p | p.1.1 0 = 0}) :
    ∃ N ∈ 𝓝 (j₁ (c₁ (halfLineMk 0, y))), ∃ N' ∈ 𝓝 (j₁ a), Disjoint N N' := by
  have hy : ((halfLineMk 0, y) : EuclideanHalfSpace 1 × F) ∈
      {p : EuclideanHalfSpace 1 × F | p.1.1 0 = 0} := halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨V, V', hV, hV', hVV⟩ := t2_separation_nhds
    (fun e => ha ⟨_, hy, e⟩ : c₁ (halfLineMk 0, y) ≠ a)
  refine ⟨_, h.image_seamBicollar_mem_nhds y hV univ_mem, _, h.image_left_mem_nhds ha hV', ?_⟩
  rw [disjoint_left]
  rintro x ⟨p, ⟨hp₁, -, hp₃⟩, rfl⟩ ⟨a', ha', hae⟩
  unfold seamBicollar at hae
  split_ifs at hae with hs
  · exact disjoint_left.1 hVV hp₁ ((h.2.1.1 hae) ▸ ha')
  · obtain ⟨z, -, hz⟩ := (h.2.2.1.2 _ _).1 hae
    have := hp₃ z hz
    rw [halfLineCoord_mk_of_nonneg (not_le.1 hs).le] at this
    exact hs this.le

/-- A seam point and a point of the second piece off the face have disjoint neighbourhoods. -/
theorem exists_disjoint_nhds_right (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (y : F) {b : B}
    (hb : b ∉ c₂ '' {p | p.1.1 0 = 0}) :
    ∃ N ∈ 𝓝 (j₁ (c₁ (halfLineMk 0, y))), ∃ N' ∈ 𝓝 (j₂ b), Disjoint N N' := by
  have hmem : ∀ z : F, ((halfLineMk 0, z) : EuclideanHalfSpace 1 × F) ∈
      {p : EuclideanHalfSpace 1 × F | p.1.1 0 = 0} :=
    fun _ => halfLineCoord_mk_of_nonneg le_rfl
  obtain ⟨U, U', hU, hU', hUU⟩ := t2_separation_nhds
    (fun e => hb ⟨_, hmem y, e⟩ : c₂ (halfLineMk 0, y) ≠ b)
  have hclosed : IsClosed (range fun z : F => c₂ (halfLineMk 0, z)) :=
    h.2.2.2.2.2.2.2.1.isClosed_range
  have hb' : b ∈ (range fun z : F => c₂ (halfLineMk 0, z))ᶜ := by
    rintro ⟨z, rfl⟩
    exact hb ⟨_, hmem z, rfl⟩
  refine ⟨_, h.image_seamBicollar_mem_nhds y univ_mem hU, _,
    h.image_right_mem_nhds hb (inter_mem hU' (hclosed.isOpen_compl.mem_nhds hb')), ?_⟩
  rw [disjoint_left]
  rintro x ⟨p, ⟨-, hp₂, -⟩, rfl⟩ ⟨b', ⟨hb₁, hb₂⟩, hbe⟩
  unfold seamBicollar at hbe
  split_ifs at hbe with hs
  · obtain ⟨z, -, hz⟩ := (h.2.2.1.2 _ _).1 hbe.symm
    exact hb₂ ⟨z, hz.symm⟩
  · exact disjoint_left.1 hUU hp₂ ((h.2.1.2 hbe) ▸ hb₁)

/-- **A gluing of Hausdorff manifolds along a face is Hausdorff.** -/
theorem t2Space (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) : T2Space X := by
  have hface : ∀ {t : EuclideanHalfSpace 1}, t.1 0 = 0 → t = halfLineMk 0 := fun ht =>
    halfLine_ext (ht.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
  -- every point is a seam point, or comes from one piece, off the face
  have hcases : ∀ x : X, (∃ y, x = j₁ (c₁ (halfLineMk 0, y))) ∨
      (∃ a, a ∉ c₁ '' {p | p.1.1 0 = 0} ∧ x = j₁ a) ∨
      ∃ b, b ∉ c₂ '' {p | p.1.1 0 = 0} ∧ x = j₂ b := by
    intro x
    rcases (h.2.2.1.1.symm ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a ∈ c₁ '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := ha
        obtain rfl := hface ht
        exact Or.inl ⟨y, rfl⟩
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · by_cases hb : b ∈ c₂ '' {p | p.1.1 0 = 0}
      · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hb
        obtain rfl := hface ht
        exact Or.inl ⟨y, ((h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).symm⟩
      · exact Or.inr (Or.inr ⟨b, hb, rfl⟩)
  -- two points off the face, one in each piece
  have hsep : ∀ {a : A} {b : B}, a ∉ c₁ '' {p | p.1.1 0 = 0} → b ∉ c₂ '' {p | p.1.1 0 = 0} →
      ∃ N ∈ 𝓝 (j₁ a), ∃ N' ∈ 𝓝 (j₂ b), Disjoint N N' := by
    intro a b ha hb
    have hc : IsClosed (range fun z : F => c₁ (halfLineMk 0, z)) :=
      h.2.2.2.2.2.2.1.1.isClosed_range
    have ha' : a ∈ (range fun z : F => c₁ (halfLineMk 0, z))ᶜ := by
      rintro ⟨z, rfl⟩
      exact ha ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    refine ⟨_, h.image_left_mem_nhds ha (hc.isOpen_compl.mem_nhds ha'), _,
      h.image_right_mem_nhds hb univ_mem, ?_⟩
    rw [disjoint_left]
    rintro x ⟨a', ha₁, rfl⟩ ⟨b', -, hbe⟩
    obtain ⟨z, hz, -⟩ := (h.2.2.1.2 _ _).1 hbe.symm
    exact ha₁ ⟨z, hz.symm⟩
  have symm : ∀ {x x' : X}, (∃ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 x', Disjoint N N') →
      ∃ N ∈ 𝓝 x', ∃ N' ∈ 𝓝 x, Disjoint N N' :=
    fun ⟨N, hN, N', hN', hd⟩ => ⟨N', hN', N, hN, hd.symm⟩
  refine t2Space_iff_disjoint_nhds.2 fun x x' hne => ?_
  suffices ∃ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 x', Disjoint N N' by
    obtain ⟨N, hN, N', hN', hd⟩ := this
    exact Filter.disjoint_of_disjoint_of_mem hd hN hN'
  rcases hcases x with ⟨y, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ <;>
    rcases hcases x' with ⟨y', rfl⟩ | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
  · exact h.exists_disjoint_nhds_seam fun e => hne (by rw [e])
  · exact h.exists_disjoint_nhds_left y ha'
  · exact h.exists_disjoint_nhds_right y hb'
  · exact symm (h.exists_disjoint_nhds_left y' ha)
  · obtain ⟨V, V', hV, hV', hd⟩ := t2_separation_nhds (fun e => hne (congrArg j₁ e) : a ≠ a')
    exact ⟨_, h.image_left_mem_nhds ha hV, _, h.image_left_mem_nhds ha' hV',
      (disjoint_image_iff h.2.1.1).2 hd⟩
  · exact hsep ha hb'
  · exact symm (h.exists_disjoint_nhds_right y' hb)
  · exact symm (hsep ha' hb)
  · obtain ⟨V, V', hV, hV', hd⟩ := t2_separation_nhds (fun e => hne (congrArg j₂ e) : b ≠ b')
    exact ⟨_, h.image_right_mem_nhds hb hV, _, h.image_right_mem_nhds hb' hV',
      (disjoint_image_iff h.2.1.2).2 hd⟩

end IsSeamGluing

end BordismB
