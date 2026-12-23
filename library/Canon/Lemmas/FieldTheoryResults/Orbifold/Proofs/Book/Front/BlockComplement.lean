/-
The complement of a block's rectangle in a connected open set is connected.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.BlockExtend

/-!
# Complements of blocks

Near a holed rectangle the two sides of it are joined round its edges.  So a connected open set
stays connected without the rectangle of a block in it.

## Main results

* `FieldTheoryResults.Orbifold.isPreconnected_sdiff_of_surroundings`: connectedness off a closed set.
* `FieldTheoryResults.Orbifold.isPreconnected_holedRect`: the rectangle is connected.
* `FieldTheoryResults.Orbifold.IsBlock.isPreconnected_sdiff`: **the complement of a block**.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Pointwise

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A connected set stays connected without a closed set which has, inside it, connected open
surroundings. -/
theorem isPreconnected_sdiff_of_surroundings {X : Type*} [TopologicalSpace X] {W U S : Set X}
    (hW : IsPreconnected W) (hU : IsOpen U) (hS : IsClosed S) (hUW : U ⊆ W) (hSU : S ⊆ U)
    (hUS : IsPreconnected (U \ S)) : IsPreconnected (W \ S) := by
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hsub hdisj => ?_
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → W \ S ⊆ u ∪ v → W \ S ∩ (u ∩ v) = ∅ →
      U \ S ⊆ u → W \ S ⊆ u ∨ W \ S ⊆ v := fun u v hu hv hsub hdisj hUu => by
    by_cases hne : (W ∩ ((u ∩ Sᶜ) ∪ U)).Nonempty
    · refine Or.inl fun x hx => by_contra fun hxu => ?_
      obtain ⟨y, hyW, hyu, hyv, hyS⟩ := hW ((u ∩ Sᶜ) ∪ U) (v ∩ Sᶜ)
        ((hu.inter hS.isOpen_compl).union hU) (hv.inter hS.isOpen_compl) (fun y hy => by
          by_cases hyS : y ∈ S
          · exact Or.inl (Or.inr (hSU hyS))
          · exact (hsub ⟨hy, hyS⟩).imp (fun h => Or.inl ⟨h, hyS⟩) fun h => ⟨h, hyS⟩)
        hne ⟨x, hx.1, (hsub hx).resolve_left hxu, hx.2⟩
      have hy : y ∈ u := hyu.elim (fun h => h.1) fun h => hUu ⟨h, hyS⟩
      exact notMem_empty y (hdisj ▸ ⟨⟨hyW, hyS⟩, hy, hyv⟩)
    · exact Or.inr fun x hx => (hsub hx).resolve_left fun h =>
        hne ⟨x, hx.1, Or.inl ⟨h, hx.2⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hUS u v hu hv
    (fun y hy => hsub ⟨hUW hy.1, hy.2⟩)
    (subset_empty_iff.1 fun y hy => hdisj.subset ⟨⟨hUW hy.1.1, hy.1.2⟩, hy.2⟩) with h | h
  · exact key u v hu hv hsub hdisj h
  · exact (key v u hv hu (fun y hy => (hsub hy).symm) (by rw [inter_comm v u]; exact hdisj) h).symm

/-- **The holed rectangle is connected.** -/
theorem isPreconnected_holedRect (g : ℕ) : IsPreconnected (holedRect g) := by
  set R := holedRect g
  set x₀ : EuclideanSpace ℝ (Fin 3) := !₂[(-1 / 2 : ℝ), 0, 0] with hx₀
  -- vertical and horizontal segments in the rectangle
  have key : ∀ s : ℝ, |s| = 1 / 2 → ∀ x ∈ R, 0 ≤ s * x 2 →
      ∃ c, c ⊆ R ∧ IsPreconnected c ∧ x ∈ c ∧ x₀ ∈ c := fun s hs x hx hsx => by
    obtain ⟨h1, h0, h2, hi⟩ := hx
    obtain ⟨hs1, hs2⟩ : s ^ 2 = 1 / 4 ∧ s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [← sq_abs, hs]
      exact ⟨by norm_num, by linarith [(abs_le.1 hs.le).1], (abs_le.1 hs.le).2⟩
    let p : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a b => !₂[a, 0, b]
    have hp : Continuous fun q : ℝ × ℝ => p q.1 q.2 := by
      simp only [p]
      fun_prop
    set A := (fun b => p (x 0) b) '' uIcc (x 2) s
    set B := (fun a => p a s) '' Icc (-1 / 2) (x 0)
    set D := (fun b => p (-1 / 2) b) '' Icc (-1 / 2) (1 / 2)
    have hx' : x = p (x 0) (x 2) := by ext j; fin_cases j <;> simp [p, h1]
    refine ⟨A ∪ B ∪ D, ?_, ?_, ?_, ?_⟩
    · rintro _ ((⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨b, hb, rfl⟩)
      · have hb' : b ∈ Icc (-1 / 2 : ℝ) (1 / 2) := uIcc_subset_Icc h2 hs2 hb
        refine ⟨by simp [p], by simpa [p] using h0, by simpa [p] using hb', fun i => ?_⟩
        have : (x 2) ^ 2 ≤ b ^ 2 := by
          rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl <;> rcases mem_uIcc.1 hb with h | h <;>
            nlinarith [h2.1, h2.2, hb'.1, hb'.2, h.1, h.2]
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        linarith [hi i]
      · refine ⟨by simp [p], ?_, by simpa [p] using hs2, fun i => ?_⟩
        · simp only [p, Matrix.cons_val_zero]
          exact ⟨ha.1, ha.2.trans h0.2⟩
        · simp only [p, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, hs1]
          nlinarith
      · exact mem_holedRect_left g hb
    · refine IsPreconnected.union (p (-1 / 2) s) (Or.inr ⟨-1 / 2, ⟨le_rfl, h0.1⟩, rfl⟩)
        ⟨s, hs2, rfl⟩ ?_ (isPreconnected_Icc.image _
          (hp.comp (continuous_const.prodMk continuous_id)).continuousOn)
      exact IsPreconnected.union (p (x 0) s) ⟨s, right_mem_uIcc, rfl⟩ ⟨x 0, ⟨h0.1, le_rfl⟩, rfl⟩
        (isPreconnected_uIcc.image _
          (hp.comp (continuous_const.prodMk continuous_id)).continuousOn)
        (isPreconnected_Icc.image _
          (hp.comp (continuous_id.prodMk continuous_const)).continuousOn)
    · exact Or.inl (Or.inl ⟨x 2, left_mem_uIcc, hx'.symm⟩)
    · exact Or.inr ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have key' : ∀ x ∈ R, ∃ c, c ⊆ R ∧ IsPreconnected c ∧ x ∈ c ∧ x₀ ∈ c := fun x hx => by
    rcases le_total 0 (x 2) with h | h
    · exact key (1 / 2) (by norm_num) x hx (mul_nonneg (by norm_num) h)
    · exact key (-1 / 2) (by norm_num) x hx (mul_nonneg_of_nonpos_of_nonpos (by norm_num) h)
  choose c hcR hc hxc hx₀c using key'
  have e : R = ⋃₀ {s | ∃ x hx, s = c x hx} := subset_antisymm
    (fun x hx => ⟨_, ⟨x, hx, rfl⟩, hxc x hx⟩) (sUnion_subset fun _ ⟨x, hx, e⟩ => e ▸ hcR x hx)
  rw [e]
  exact isPreconnected_sUnion x₀ _ (fun _ ⟨x, hx, e⟩ => e ▸ hx₀c x hx)
    fun _ ⟨x, hx, e⟩ => e ▸ hc x hx

/-- The thickened rectangle is connected off the rectangle. -/
theorem isPreconnected_thickening_sdiff_holedRect (g : ℕ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (thickening r (holedRect g) \ holedRect g) := by
  set R := holedRect g
  set T := thickening r R
  set Z := {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0} ∩ (T \ R)
  set p₀ : EuclideanSpace ℝ (Fin 3) := !₂[-1 / 2 - r / 2, 0, 0] with hp₀
  have hp₀Z : p₀ ∈ Z := by
    refine ⟨by simp [p₀], mem_thickening_of_sum_abs_lt _ (mem_holedRect_left g (t := 0)
      ⟨by norm_num, by norm_num⟩) ?_, fun h => ?_⟩
    · simp [p₀, abs_of_pos (half_pos hr)]
      linarith
    · have := h.2.1.1
      simp [p₀] at this
      linarith
  have half : ∀ σ : ℝ, σ ^ 2 = 1 → IsPreconnected ({x | 0 < σ * x 1} ∩ T ∪ Z) := fun σ hσ => by
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    have e : {x : EuclideanSpace ℝ (Fin 3) | 0 < σ * x 1} ∩ T =
        (fun q : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) => q.1 + q.2) ''
            (R ×ˢ ({v | 0 < σ * v 1} ∩ ball 0 r)) := by
      ext x
      constructor
      · rintro ⟨hx, hxT⟩
        obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hxT
        exact ⟨(y, x - y), ⟨hy, by simpa [hy.1] using hx, by simpa [dist_eq_norm] using hxy⟩,
          add_sub_cancel y x⟩
      · rintro ⟨⟨y, v⟩, ⟨hy, hv, hvr⟩, rfl⟩
        exact ⟨by simpa [(show y ∈ R from hy).1] using hv,
          mem_thickening_iff.2 ⟨y, hy, by simpa [dist_eq_norm] using hvr⟩⟩
    have hP : IsPreconnected ({x : EuclideanSpace ℝ (Fin 3) | 0 < σ * x 1} ∩ T) := by
      rw [e]
      refine ((isPreconnected_holedRect g).prod (Convex.isPreconnected ?_)).image _
        continuous_add.continuousOn
      exact (convex_halfSpace_gt ⟨fun x y => by simp [mul_add], fun a x => by simp; ring⟩ 0).inter
        (convex_ball 0 r)
    refine hP.subset_closure subset_union_left (union_subset subset_closure fun x hx => ?_)
    obtain ⟨hx1, hxT, -⟩ := hx
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => x + (u * σ) • EuclideanSpace.single 1 1
    have hγ : Continuous γ := by fun_prop
    have hγ0 : γ 0 = x := by simp [γ]
    refine mem_closure_of_tendsto (f := γ) (b := 𝓝[>] 0)
      ((hγ0 ▸ hγ.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin, (hγ.tendsto 0).eventually
      (hγ0.symm ▸ isOpen_thickening.mem_nhds hxT) |>.filter_mono nhdsWithin_le_nhds] with u hu huT
    refine ⟨?_, huT⟩
    have hx1' : x 1 = 0 := hx1
    simp only [γ, mem_ofPred_eq]
    simp [hx1']
    rw [show σ * (u * σ) = u * σ ^ 2 by ring, hσ, mul_one]
    exact hu
  have e : T \ R = ({x : EuclideanSpace ℝ (Fin 3) | 0 < 1 * x 1} ∩ T ∪ Z) ∪
      ({x : EuclideanSpace ℝ (Fin 3) | 0 < -1 * x 1} ∩ T ∪ Z) := by
    ext x
    constructor
    · rintro ⟨hxT, hxR⟩
      rcases lt_trichotomy (x 1) 0 with h | h | h
      · exact Or.inr (Or.inl ⟨by simpa using h, hxT⟩)
      · exact Or.inl (Or.inr ⟨h, hxT, hxR⟩)
      · exact Or.inl (Or.inl ⟨by simpa using h, hxT⟩)
    · rintro ((⟨h, hxT⟩ | h) | (⟨h, hxT⟩ | h))
      all_goals first
        | exact h.2
        | exact ⟨hxT, fun hR => by simp [hR.1] at h⟩
  rw [e]
  exact IsPreconnected.union p₀ (Or.inr hp₀Z) (Or.inr hp₀Z) (half 1 (by norm_num))
    (half (-1) (by norm_num))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- **The complement of a block.**  A connected open set stays connected without the rectangle of
a block in it. -/
theorem IsBlock.isPreconnected_sdiff {g : ℕ} {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsBlock o g e)
    {W : Set M}
    (hWo : IsOpen W) (hW : IsPreconnected W) (heW : MapsTo e (holedRect g) W) :
    IsPreconnected (W \ e '' holedRect g) := by
  obtain ⟨δ, hδ, -, hinj, hgood⟩ := he.exists_neighbourhood hWo heW
  set T := thickening (4 * δ) (holedRect g)
  have hcont : ContinuousOn e T := fun x hx =>
    (hgood x hx).2.1.contMDiffAt.continuousAt.continuousWithinAt
  have hsub : holedRect g ⊆ T := self_subset_thickening (by linarith) _
  refine isPreconnected_sdiff_of_surroundings hW (U := e '' T) ?_
    ((isCompact_holedRect g).image_of_continuousOn (hcont.mono hsub)).isClosed
    (image_subset_iff.2 fun x hx => (hgood x hx).1) (image_mono hsub) ?_
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := (hgood x hx).2.1
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter isOpen_thickening) inter_subset_left).mem_nhds
      ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
    exact ⟨y, hyT, hΦ hy⟩
  · rw [← hinj.image_sdiff_subset hsub]
    exact (isPreconnected_thickening_sdiff_holedRect g (by linarith)).image _
      (hcont.mono sdiff_subset)

end FieldTheoryResults.Orbifold

end
