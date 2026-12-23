/-
An embedded piece of a gluing extends to a neighbourhood.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending the embedding of a piece of a gluing

Let the first piece of a gluing be embedded in a manifold so that its collar at the seam
continues to a bicollar there.  Then the inclusion of the piece into the gluing, read on its
image, extends to an embedding of a neighbourhood of the image.

## Main results

* `FieldTheoryResults.Orbifold.exists_embedding_extension`: the extension.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {W₁ : BordismB M N}
  {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace H Y] [IsManifold J ∞ Y]

/-- **An embedded piece of a gluing extends to a neighbourhood.**  The embedding `ι` of the first
piece is smooth and oriented off the seam, and at the seam it continues to the bicollar `B`. -/
theorem exists_embedding_extension [Nonempty X.carrier]
    (h : BordismB.IsGluing W₁ W₂ X j₁ j₂) (o : Manifold.Orientation J Y) (ι : W₁.carrier → Y)
    (hι : Continuous ι) (hinj : Injective ι)
    (hloc : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) J ∞ ι w ∧ W₁.orientation.PreservesAt o ι w)
    (B : ℝ × N.carrier → Y)
    (hB : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) J ∞ B (0, y) ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ), y),
        p.1 ≤ 0 → B p = ι (W₁.outCollar (Manifold.halfLineMk (-p.1), p.2))) :
    ∃ U : Set Y, IsOpen U ∧ range ι ⊆ U ∧ ∃ e : Y → X.carrier, InjOn e U ∧
      (∀ y ∈ U, IsLocalDiffeomorphAt J (𝓡∂ (m + 1)) ∞ e y ∧ o.PreservesAt X.orientation e y) ∧
      e ∘ ι = j₁ := by
  classical
  let bX := BordismB.bicollar W₁ W₂ j₁ j₂
  have hB0 : ∀ y, B (0, y) = ι (W₁.outCollar (Manifold.halfLineMk 0, y)) := fun y => by
    simpa using (hB y).2.self_of_nhds le_rfl
  -- the bicollar is injective near the seam
  obtain ⟨O, hOo, hO0, hOinj⟩ : ∃ O, IsOpen O ∧ {(0 : ℝ)} ×ˢ univ ⊆ O ∧ InjOn B O := by
    refine Set.InjOn.exists_isOpen_superset (s := {(0 : ℝ)} ×ˢ (univ : Set N.carrier)) ?_
      (isCompact_singleton.prod isCompact_univ) ?_ ?_
    · rintro ⟨_, y⟩ ⟨rfl, -⟩ ⟨_, y'⟩ ⟨rfl, -⟩ hyy'
      rw [hB0, hB0] at hyy'
      rw [(Prod.mk.inj (W₁.injective_outCollar (hinj hyy'))).2]
    · rintro ⟨_, y⟩ ⟨rfl, -⟩
      exact (hB y).1.contMDiffAt.continuousAt
    · rintro ⟨_, y⟩ ⟨rfl, -⟩
      obtain ⟨Φ, hy, hΦ⟩ := (hB y).1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hy, fun a ha b hb hab =>
        Φ.toPartialEquiv.injOn ha hb ((hΦ ha).symm.trans (hab.trans (hΦ hb)))⟩
  let e : Y → X.carrier := Function.extend ι j₁
    (Function.extend (fun p : O => B p) (fun p : O => bX p) fun _ => Classical.arbitrary _)
  have heι : e ∘ ι = j₁ := funext fun w => hinj.extend_apply _ _ w
  -- near the seam the extension is the bicollar of the gluing
  have hseam : ∀ y, (e ∘ B) =ᶠ[𝓝 ((0 : ℝ), y)] bX := fun y => by
    let q : EuclideanHalfSpace 1 × N.carrier → ℝ × N.carrier := fun q => (-(q.1.1 0), q.2)
    have hq : Continuous q :=
      ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)).neg.prodMk
        continuous_snd
    obtain ⟨A, hA, hAo, hA0⟩ := eventually_nhds_iff.1
      ((hB y).2.and (hOo.mem_nhds (hO0 ⟨rfl, mem_univ y⟩)))
    let C := ι '' (W₁.outCollar '' (q ⁻¹' A))ᶜ
    have hC : IsClosed C :=
      ((W₁.isOpenEmbedding_outCollar.isOpenMap _ (hAo.preimage hq)).isClosed_compl.isCompact.image
        hι).isClosed
    have hC0 : B (0, y) ∉ C := by
      rintro ⟨w, hw, hwe⟩
      rw [hB0] at hwe
      exact hw ⟨(Manifold.halfLineMk 0, y), by simpa [q, Manifold.halfLineMk] using hA0,
        (hinj hwe).symm⟩
    filter_upwards [hAo.mem_nhds hA0,
      (hB y).1.contMDiffAt.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds hC0)]
      with p hp hpC
    rcases le_or_gt p.1 0 with hp1 | hp1
    · show e (B p) = bX p
      rw [(hA p hp).1 hp1]
      show (e ∘ ι) _ = _
      rw [heι]
      simp [bX, BordismB.bicollar, hp1]
    · have hne : ¬ ∃ w, ι w = B p := by
        rintro ⟨w, hw⟩
        have hw' : w ∈ W₁.outCollar '' (q ⁻¹' A) := by
          by_contra hw'
          exact hpC ⟨w, hw', hw⟩
        obtain ⟨r, hr, rfl⟩ := hw'
        have hle : (q r).1 ≤ 0 := neg_nonpos.2 r.1.2
        have hr' : Manifold.halfLineMk (-(q r).1) = r.1 := by
          simp only [q, neg_neg]
          exact Manifold.halfLineMk_coord r.1
        have hBr := (hA _ hr).1 hle
        rw [hr'] at hBr
        have : p = q r := hOinj (hA p hp).2 (hA _ hr).2 (hw.symm.trans hBr.symm)
        rw [this] at hp1
        exact absurd hle (not_le.2 hp1)
      show e (B p) = bX p
      simp only [e]
      rw [Function.extend_apply' _ _ _ hne,
        show B p = (fun p : O => B p) ⟨p, (hA p hp).2⟩ from rfl,
        Injective.extend_apply (f := fun p : O => B p) (fun a b hab =>
          Subtype.ext (hOinj a.2 b.2 hab))]
  -- the extension is an oriented local diffeomorphism along the image
  have hgood : ∀ w, IsLocalDiffeomorphAt J (𝓡∂ (m + 1)) ∞ e (ι w) ∧
      o.PreservesAt X.orientation e (ι w) := by
    have hoff : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt J (𝓡∂ (m + 1)) ∞ e (ι w) ∧ o.PreservesAt X.orientation e (ι w) :=
      fun w hw => by
        have he : IsLocalDiffeomorphAt J (𝓡∂ (m + 1)) ∞ e (ι w) :=
          Manifold.isLocalDiffeomorphAt_of_comp_right (hloc w hw).1
            (heι ▸ h.isLocalDiffeomorphAt_left w hw)
        exact ⟨he, Manifold.Orientation.PreservesAt.of_comp_right (hloc w hw).2
          (heι ▸ h.preservesAt_left w hw) (he.mdifferentiableAt (by simp))
          ((hloc w hw).1.mdifferentiableAt (by simp))⟩
    intro w
    by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
    · rw [W₁.image_outCollar_zero] at hw
      obtain ⟨y, rfl⟩ := hw
      have he : IsLocalDiffeomorphAt J (𝓡∂ (m + 1)) ∞ e (B (0, y)) :=
        Manifold.isLocalDiffeomorphAt_of_comp_right (hB y).1
          (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt_bicollar y)
            (hseam y).symm)
      rw [hB0] at he
      refine ⟨he, Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
        (by simp) he ?_⟩
      let γ : ℝ → Y := fun t => ι (W₁.outCollar (Manifold.halfLineMk t, y))
      have hmk : Continuous Manifold.halfLineMk := Manifold.continuous_halfLineMk
      have hγ : Continuous γ := hι.comp (W₁.continuous_outCollar.comp
        (hmk.prodMk continuous_const))
      refine mem_closure_of_tendsto (hγ.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun t ht => ?_)
      refine (hoff _ ?_).2
      rintro ⟨r, hr, hre⟩
      have h1 := (Prod.mk.inj (W₁.injective_outCollar hre)).1
      rw [mem_ofPred_eq, h1] at hr
      simp only [Manifold.halfLineMk, PiLp.single_apply, if_pos] at hr
      exact absurd hr (ne_of_gt (lt_max_of_lt_left ht))
    · exact hoff w hw
  obtain ⟨U, hUo, hUι, hU⟩ : ∃ U, IsOpen U ∧ range ι ⊆ U ∧ InjOn e U := by
    refine Set.InjOn.exists_isOpen_superset ?_ (isCompact_range hι) ?_ ?_
    · rintro _ ⟨w, rfl⟩ _ ⟨w', rfl⟩ hww'
      change (e ∘ ι) w = (e ∘ ι) w' at hww'
      rw [heι] at hww'
      rw [h.injective_left hww']
    · rintro _ ⟨w, rfl⟩
      exact (hgood w).1.contMDiffAt.continuousAt
    · rintro _ ⟨w, rfl⟩
      obtain ⟨Φ, hy, hΦ⟩ := (hgood w).1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hy, fun a ha b hb hab =>
        Φ.toPartialEquiv.injOn ha hb ((hΦ ha).symm.trans (hab.trans (hΦ hb)))⟩
  let V := {y | IsLocalDiffeomorphAt J (𝓡∂ (m + 1)) ∞ e y ∧ o.PreservesAt X.orientation e y}
  refine ⟨U ∩ interior V, hUo.inter isOpen_interior, ?_, e, hU.mono inter_subset_left,
    fun y hy => interior_subset (s := V) hy.2, heι⟩
  rintro _ ⟨w, rfl⟩
  refine ⟨hUι (mem_range_self w), mem_interior_iff_mem_nhds.2 ?_⟩
  obtain ⟨Φ, hw, hΦ⟩ := (hgood w).1
  filter_upwards [(hgood w).2.eventually ((hgood w).1.contMDiffAt.of_le (by simp)),
    Φ.open_source.mem_nhds hw] with y hy hyΦ
  exact ⟨⟨Φ, hyΦ, hΦ⟩, hy⟩

end FieldTheoryResults.Orbifold

end
