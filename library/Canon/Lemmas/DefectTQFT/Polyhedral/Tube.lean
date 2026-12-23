/-
Tubes of a line in a space of dimension three, and arcs on their axes.
-/
import Canon.Lemmas.FloerAnalysis.TRI.EndRays
import Canon.Lemmas.Triangulation.CurveExtension

/-!
# Tubes of a line

A tube of a line is an open embedding of the product of the plane and the line whose axis is the
part of the line in it.  A compact piece of the line is cut by finitely many points into arcs, each
on the axis of a tube.

## Main definitions

* `CutOpen.IsTube L f`: the map `f` is a tube of the line `L`.

## Main results

* `CutOpen.IsTube.exists_arcs`: arcs on the axes of tubes.
-/

open Set Filter Topology
open scoped Manifold

namespace CutOpen

variable {X : Type*} [TopologicalSpace X] {K L : Set X}

/-- The map `f` is an open neighbourhood of a piece of the line `L`, which is its axis. -/
structure IsTube (L : Set X) (f : ℂ × ℝ → X) : Prop where
  /-- The tube is an open set. -/
  isOpenEmbedding : IsOpenEmbedding f
  /-- The line is the axis. -/
  mem_iff (p : ℂ × ℝ) : f p ∈ L ↔ p.1 = 0

namespace IsTube

/-- A tube is changed by a homeomorphism that keeps the axis. -/
theorem comp {f : ℂ × ℝ → X} (hf : IsTube L f) {T : ℂ × ℝ ≃ₜ ℂ × ℝ}
    (hT : ∀ p, (T p).1 = 0 ↔ p.1 = 0) : IsTube L (f ∘ T) :=
  ⟨hf.isOpenEmbedding.comp T.isOpenEmbedding, fun p => (hf.mem_iff _).trans (hT p)⟩

/-- The axis of a tube gives a chart of the curve `K` with values in the half line. -/
theorem exists_halfLine_chart (hKL : K ⊆ L) {f : ℂ × ℝ → X} (hf : IsTube L f) {x : K}
    (hx : f (0, 0) = x) (h : (∀ t, f (0, t) ∈ K) ∨ ∀ t, f (0, t) ∈ K ↔ 0 ≤ t) :
    ∃ Φ : OpenPartialHomeomorph K (EuclideanHalfSpace 1), x ∈ Φ.source ∧
      (∀ y ∈ Φ.source, ∃ t, f (0, t) = y) ∧ ((∃ t, f (0, t) ∉ K) → (Φ x).1 0 = 0) := by
  -- the part of the axis in `K` is open in `K`
  have key {D : Type} [TopologicalSpace D] {κ : D → ℝ} (hκ : IsEmbedding κ)
      (hD : ∀ t, f (0, t) ∈ K ↔ t ∈ range κ) :
      ∃ ψ : D → K, IsOpenEmbedding ψ ∧ ∀ d, (ψ d : X) = f (0, κ d) := by
    let ψ (d : D) : K := ⟨f (0, κ d), (hD _).2 ⟨d, rfl⟩⟩
    have he : IsEmbedding fun d => f (0, κ d) :=
      hf.isOpenEmbedding.isEmbedding.comp ((isEmbedding_prodMkRight (0 : ℂ)).comp hκ)
    refine ⟨ψ, ⟨.of_comp (he.continuous.subtype_mk _) continuous_subtype_val he, ?_⟩, fun d => rfl⟩
    have hr : range ψ = Subtype.val ⁻¹' range f := by
      ext y
      constructor
      · rintro ⟨d, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨⟨z, t⟩, hy⟩
        obtain rfl : z = 0 := (hf.mem_iff (z, t)).1 (hy ▸ hKL y.2)
        obtain ⟨d, rfl⟩ := (hD t).1 (hy ▸ y.2)
        exact ⟨d, Subtype.ext hy⟩
    rw [hr]
    exact hf.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
  have hchart {D : Type} [TopologicalSpace D] [Nonempty D] {ψ : D → K} (hψ : IsOpenEmbedding ψ)
      (Φ : OpenPartialHomeomorph D (EuclideanHalfSpace 1)) {d : D} (hd : d ∈ Φ.source)
      (hdx : ψ d = x) : x ∈ ((hψ.toOpenPartialHomeomorph ψ).symm.trans Φ).source ∧
        ((hψ.toOpenPartialHomeomorph ψ).symm.trans Φ) x = Φ d := by
    have h1 : (hψ.toOpenPartialHomeomorph ψ).symm x = d := by
      rw [← hdx, hψ.toOpenPartialHomeomorph_left_inv]
    refine ⟨⟨⟨d, trivial, hdx⟩, ?_⟩, ?_⟩
    · show (hψ.toOpenPartialHomeomorph ψ).symm x ∈ Φ.source
      rwa [h1]
    · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h1]
  rcases h with h | h
  · obtain ⟨ψ, hψ, hψf⟩ := key .id fun t => by simp [h t]
    obtain ⟨Φ, hΦ, -⟩ := FloerAnalysis.exists_chart_halfLine_pos (M := ℝ) (p := 0)
      ⟨.refl ℝ, trivial⟩
    refine ⟨_, (hchart hψ Φ hΦ (Subtype.ext ((hψf 0).trans hx))).1, ?_, fun ⟨t, ht⟩ =>
      absurd (h t) ht⟩
    rintro y ⟨⟨d, -, rfl⟩, -⟩
    exact ⟨d, (hψf d).symm⟩
  · have hκ : IsEmbedding Manifold.halfLineCoord := Function.LeftInverse.isEmbedding
      Manifold.halfLineMk_coord Manifold.continuous_halfLineMk Manifold.continuous_halfLineCoord
    obtain ⟨ψ, hψ, hψf⟩ := key hκ fun t => (h t).trans
      ⟨fun ht => ⟨_, Manifold.halfLineCoord_mk_of_nonneg ht⟩, by
        rintro ⟨d, rfl⟩
        exact Manifold.halfLineCoord_nonneg d⟩
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    have := hchart hψ (.refl _) (d := Manifold.halfLineMk 0) trivial
      (Subtype.ext ((hψf _).trans (by rw [h0, hx])))
    refine ⟨_, this.1, ?_, fun _ => ?_⟩
    · rintro y ⟨⟨d, -, rfl⟩, -⟩
      exact ⟨_, (hψf d).symm⟩
    · rw [this.2]
      exact h0

universe u

/-- **Cutting a line into arcs.**  A compact part `K` of the line is cut by finitely many points,
its ends among them, into finitely many arcs, each on the axis of a tube. -/
theorem exists_arcs {X : Type u} [TopologicalSpace X] {K L : Set X} [T2Space X] (hK : IsCompact K)
    (hKL : K ⊆ L) {g : X → ℂ × ℝ → X} (hg : ∀ x ∈ K, IsTube L (g x) ∧ g x (0, 0) = x ∧
      ((∀ t, g x (0, t) ∈ K) ∨ ∀ t, g x (0, t) ∈ K ↔ 0 ≤ t)) :
    ∃ (P : Set X) (J : Type u) (x : J → X) (c e : J → ℝ), P.Finite ∧ P ⊆ K ∧ Finite J ∧
      (∀ y ∈ K, (∃ t, g y (0, t) ∉ K) → y ∈ P) ∧ (∀ i, x i ∈ K) ∧ (∀ i, c i < e i) ∧
      (∀ i, ∀ t ∈ Icc (c i) (e i), g (x i) (0, t) ∈ K) ∧
      (∀ i, g (x i) (0, c i) ∈ P ∧ g (x i) (0, e i) ∈ P) ∧
      (∀ i, ∀ t ∈ Ioo (c i) (e i), g (x i) (0, t) ∉ P) ∧
      (∀ i j, ∀ t ∈ Ioo (c i) (e i), ∀ t' ∈ Ioo (c j) (e j),
        g (x i) (0, t) = g (x j) (0, t') → i = j) ∧
      ∀ y ∈ K, ∃ i, ∃ t ∈ Icc (c i) (e i), g (x i) (0, t) = y := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  choose Φ hΦ hΦg hΦ0 using fun x : K =>
    exists_halfLine_chart hKL (hg x x.2).1 (hg x x.2).2.1 (hg x x.2).2.2
  let : ChartedSpace (EuclideanHalfSpace 1) K :=
    { atlas := range Φ
      chartAt := Φ
      mem_chart_source := hΦ
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  obtain ⟨P, J, γ, hP, hJ, hb, hγ, hchart, hends, hout, hinj, hcov⟩ :=
    FloerAnalysis.OneManifold.exists_arcs K
  choose x hx using hchart
  -- the coordinate of the tube along an arc
  have harc (i : J) : ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g (x i) (0, θ s) = γ i s := by
    have hgi := (hg (x i) (x i).2).1.isOpenEmbedding
    have h (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : g (x i) (0, ((hgi.toOpenPartialHomeomorph _).symm
        (γ i s)).2) = γ i s := by
      obtain ⟨t, ht⟩ := hΦg _ _ (hx i s hs)
      rw [← ht, hgi.toOpenPartialHomeomorph_left_inv]
    refine ⟨_, fun s hs => ?_, h⟩
    refine ContinuousWithinAt.comp (t := univ) continuous_snd.continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt ?_
        (continuous_subtype_val.continuousAt.comp_continuousWithinAt (hγ i s hs))) (mapsTo_univ _ _)
    obtain ⟨t, ht⟩ := hΦg _ _ (hx i s hs)
    exact (hgi.toOpenPartialHomeomorph _).continuousAt_symm ⟨(0, t), trivial, ht⟩
  choose θ hθ hθγ using harc
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hγi (i : J) : InjOn (γ i) (Icc 0 1) := fun s hs s' hs' h => by
    obtain ⟨h0, h1, hne⟩ := hends i
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | hs'
    exacts [rfl, absurd h hne, absurd (h ▸ h0) (hout i s' hs'), absurd h.symm hne, rfl,
      absurd (h ▸ h1) (hout i s' hs'), absurd (h ▸ h0) (hout i s hs), absurd (h ▸ h1) (hout i s hs),
      (hinj i i s hs s' hs' h).2]
  have hθi (i : J) : InjOn (θ i) (Icc 0 1) := fun s hs s' hs' h =>
    hγi i hs hs' (Subtype.ext (by rw [← hθγ i s hs, ← hθγ i s' hs', h]))
  let c (i : J) : ℝ := min (θ i 0) (θ i 1)
  let e (i : J) : ℝ := max (θ i 0) (θ i 1)
  have hpre (i : J) (t : ℝ) (ht : t ∈ Icc (c i) (e i)) : ∃ s ∈ Icc (0 : ℝ) 1, θ i s = t := by
    have := intermediate_value_uIcc (f := θ i) (a := 0) (b := 1)
      (by rw [uIcc_of_le h01]; exact hθ i) ht
    rwa [uIcc_of_le h01] at this
  have hpre' (i : J) (t : ℝ) (ht : t ∈ Ioo (c i) (e i)) : ∃ s ∈ Ioo (0 : ℝ) 1, θ i s = t := by
    obtain ⟨s, hs, rfl⟩ := hpre i t (Ioo_subset_Icc_self ht)
    obtain ⟨h1, h2⟩ := ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs
    · simp only [c, e, min_lt_iff, lt_max_iff, lt_self_iff_false, false_or] at h1 h2
      exact absurd h1 h2.not_gt
    · simp only [c, e, min_lt_iff, lt_max_iff, lt_self_iff_false, or_false] at h1 h2
      exact absurd h1 h2.not_gt
    · exact ⟨s, hs, rfl⟩
  have himg (i : J) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : θ i s ∈ Icc (c i) (e i) := by
    have h0 := left_mem_Icc.2 h01
    have h1 := right_mem_Icc.2 h01
    rcases (hθ i).strictMonoOn_of_injOn_Icc' h01 (hθi i) with h | h
    · exact ⟨(min_le_left _ _).trans (h.monotoneOn h0 hs hs.1),
        (h.monotoneOn hs h1 hs.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (h.antitoneOn hs h1 hs.2),
        (h.antitoneOn h0 hs hs.1).trans (le_max_left _ _)⟩
  refine ⟨Subtype.val '' P, J, fun i => x i, c, e, hP.image _, Subtype.coe_image_subset _ _,
    hJ.to_subtype, fun y hy h => ?_,
    fun i => (x i).2, fun i => ?_, fun i t ht => ?_, fun i => ?_, fun i t ht => ?_,
    fun i j t ht t' ht' h => ?_, fun y hy => ?_⟩
  · exact ⟨⟨y, hy⟩, hb (FloerAnalysis.OneManifold.isBoundaryPoint_iff_coord.2 (hΦ0 ⟨y, hy⟩ h)), rfl⟩
  · exact min_lt_max.2 fun h => zero_ne_one (hθi i (left_mem_Icc.2 h01) (right_mem_Icc.2 h01) h)
  · obtain ⟨s, hs, rfl⟩ := hpre i t ht
    exact hθγ i s hs ▸ (γ i s).2
  · have h0 : g (x i) (0, θ i 0) ∈ Subtype.val '' P :=
      ⟨_, (hends i).1, (hθγ i 0 (left_mem_Icc.2 h01)).symm⟩
    have h1 : g (x i) (0, θ i 1) ∈ Subtype.val '' P :=
      ⟨_, (hends i).2.1, (hθγ i 1 (right_mem_Icc.2 h01)).symm⟩
    rcases le_total (θ i 0) (θ i 1) with h | h
    · rw [show c i = θ i 0 from min_eq_left h, show e i = θ i 1 from max_eq_right h]
      exact ⟨h0, h1⟩
    · rw [show c i = θ i 1 from min_eq_right h, show e i = θ i 0 from max_eq_left h]
      exact ⟨h1, h0⟩
  · obtain ⟨s, hs, rfl⟩ := hpre' i t ht
    rw [hθγ i s (Ioo_subset_Icc_self hs)]
    rintro ⟨z, hz, hzs⟩
    exact hout i s hs (Subtype.ext hzs ▸ hz)
  · obtain ⟨s, hs, rfl⟩ := hpre' i t ht
    obtain ⟨s', hs', rfl⟩ := hpre' j t' ht'
    rw [hθγ i s (Ioo_subset_Icc_self hs), hθγ j s' (Ioo_subset_Icc_self hs')] at h
    exact (hinj i j s hs s' hs' (Subtype.ext h)).1
  · obtain ⟨i, s, hs, h⟩ := hcov ⟨y, hy⟩
    exact ⟨i, θ i s, himg i s hs, (hθγ i s hs).trans (congrArg Subtype.val h)⟩

end IsTube

end CutOpen
