import Canon.HeegaardFloer.Hat
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.CellModel
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareCorners
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareStrip
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions

/-!
# The corners of a cell code are the darts

A cell code read off the circles of a system, whichever orientation its charts have, reads as the
square map of a frame of the system: its corners go to the quadrants at the crossings, and a step
along the boundary of a face to a step along an edge.

## Main results

* `FloerAnalysis.BDC.exists_readsAs`.
-/

noncomputable section

open Set Filter Function Metric HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.BDC

open CodeDarts (endColour)
open Canon Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)

attribute [local implicit_reducible] CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g k : ℕ} {H : CurveSystem S g k}
  {o : ManifoldOrientation (𝓡 2) S} {m n : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin n} {P : Finset (Fin m × ZMod 4)}

/-- The complex numbers as the plane of the charts. -/
private def plane : ℂ ≃ₜ E2 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph

private theorem plane_apply (z : ℂ) : plane z 0 = z.re ∧ plane z 1 = z.im := by
  simp [plane]

private theorem mem_sector_iff {z : ℂ} {j : ZMod 4} :
    z ∈ sector j ↔ ‖z‖ < 1 ∧ plane z ∈ openQuadrant j := by
  obtain ⟨h₀, h₁⟩ := plane_apply z
  refine and_congr Iff.rfl ?_
  fin_cases j <;>
    simp [openQuadrant, quadrant, h₀, h₁, ZMod.val, pow_succ, and_comm]

/-- The ray numbered `j` is beside the quadrant numbered `j`. -/
private theorem plane_ray {r : ℝ} (hr : 0 < r) (j : ZMod 4) :
    plane ((r : ℂ) * Complex.I ^ j.val) ∈ halfAxis (!endColour ((0 : Fin 1), j)) j := by
  have hcol : ∀ i : Fin 4,
      (![true, false, true, false] : Fin 4 → Bool) i = !decide (i = 1 ∨ i = 3) := by decide
  have key : ∀ i : Fin 4,
      plane ((r : ℂ) * Complex.I ^ (i : ℕ)) ∈ halfAxis (![true, false, true, false] i) i := by
    intro i
    obtain ⟨h₀, h₁⟩ := plane_apply ((r : ℂ) * Complex.I ^ (i : ℕ))
    fin_cases i <;> simp [pow_succ] at h₀ h₁ ⊢ <;>
      simp [halfAxis, axisMap, quadrant, h₀, h₁, hr]
  have := key j
  rw [hcol j] at this
  exact this

/-- The quadrants across the two axes, by the colour of the ray. -/
private theorem flipSide_eq : ∀ j : Fin 4,
    flipSide true j = (bif decide (j = 1 ∨ j = 3) then j + 1 else j + 3) ∧
      flipSide false j = (bif decide (j = 1 ∨ j = 3) then j + 3 else j + 1) ∧
      flipSide (!decide (j = 1 ∨ j = 3)) j = j - 1 := by
  decide

/-- The cell code of a system reads as its square map: a corner goes to the dart of its quadrant,
whose edge leaves along the ray of the end of the corner. -/
theorem exists_readsAs (F : H.CurveFrame o) {a b : Fin n × Circle → S} {w : S}
    {pt : Fin m → S} {c : Fin m → OpenPartialHomeomorph (univ : Set S) ℂ}
    (hα : range a = H.alphaUnion) (hβ : range b = H.betaUnion) (hw : range H.base = {w})
    (h : IsReadOff (univ : Set S) a b w edge circ P pt c) :
    ∃ σ : Fin m × ZMod 4 ≃ H.Dart, ReadsAs F.toSquareMap edge P σ ∧
      (∀ d, ((σ d).1 : S) = pt d.1) ∧
      (∀ d, ∀ᶠ r : ℝ in 𝓝[>] 0, (((c d.1).symm ((r : ℂ) * Complex.I ^ d.2.val)) : S) ∈
        F.edgeArc (!endColour d) (σ d)) ∧
      ∀ d, cornerSet (c d.1) d.2 ⊆ H.regionSet (dartRegion F.isTransverse (σ d)) := by
  obtain ⟨⟨hinj, hpt⟩, -, hchart, -, hedge, ⟨⟨-, hwoff⟩, hP⟩, -, -⟩ := h
  simp only [hα, hβ] at hpt hchart hedge hP hwoff
  have hC : (univ : Set S) \ (H.alphaUnion ∪ H.betaUnion) = H.complement :=
    (compl_eq_univ_sdiff _).symm
  let q : Fin m → H.crossings := fun p => ⟨pt p, (hpt _).1 ⟨p, rfl⟩⟩
  -- the charts of the code on the surface
  let K : Fin m → OpenPartialHomeomorph S E2 := fun p =>
    ((Homeomorph.Set.univ S).symm.toOpenPartialHomeomorph ≫ₕ c p) ≫ₕ plane.toOpenPartialHomeomorph
  have hball : ∀ p (z : ℂ), ‖z‖ < 1 → ((c p).symm z : S) ∈ (K p).source ∧
      K p ((c p).symm z : S) = plane z := fun p z hz => by
    have ht : z ∈ (c p).target := by rw [(hchart p).1]; simpa using hz
    refine ⟨⟨⟨trivial, (c p).map_target ht⟩, trivial⟩, ?_⟩
    show plane (c p ((c p).symm z)) = _
    rw [(c p).right_inv ht]
  have hK : ∀ p, H.IsAxesChart (K p) (q p) := fun p => by
    obtain ⟨htgt, hzero, hax⟩ := hchart p
    refine ⟨show pt p ∈ (K p).source from hzero ▸ (hball p 0 (by simp)).1, ?_, fun z hz A => ?_⟩
    · show K p (pt p) = 0
      rw [← hzero, (hball p 0 (by simp)).2]
      ext i; fin_cases i <;> simp [plane_apply]
    obtain ⟨⟨-, hz'⟩, -⟩ := hz
    set u := c p ⟨z, mem_univ z⟩
    have hu : u ∈ ball (0 : ℂ) 1 := htgt ▸ (c p).map_source hz'
    obtain ⟨hA, hB⟩ := hax u hu
    rw [show (c p).symm u = ⟨z, mem_univ z⟩ from (c p).left_inv hz'] at hA hB
    obtain ⟨h₀, h₁⟩ := plane_apply u
    show _ ↔ axisMap A (plane u) 1 = 0
    cases A
    · rw [(axisMap_false_apply _).2, neg_eq_zero, h₀]
      exact hB
    · simp only [axisMap, ContinuousLinearMap.id_apply, h₁]
      exact hA
  choose π hquad hflip hhalf using fun p =>
    exists_quadrantPerm (hK p) (F.isAxesChart_dartChart (q p))
  let f : Fin m × ZMod 4 → H.Dart := fun d => (q d.1, π d.1 d.2)
  have hq : Injective q := fun p p' e => hinj (congrArg Subtype.val e)
  have hf : Bijective f := by
    refine ⟨fun d d' e => ?_, fun D => ?_⟩
    · obtain ⟨p, j⟩ := d
      obtain ⟨p', j'⟩ := d'
      obtain rfl : p = p' := hq (congrArg Prod.fst e)
      exact Prod.ext rfl ((π p).injective (congrArg Prod.snd e))
    · obtain ⟨p, hp⟩ := (hpt _).2 D.1.2
      exact ⟨(p, (π p).symm D.2), Prod.ext (Subtype.ext hp) ((π p).apply_symm_apply _)⟩
  have hflipA : ∀ (A : Bool) (p : Fin m) (j : ZMod 4),
      H.flipDart A (f (p, j)) = f (p, flipSide A j) := fun A p j =>
    Prod.ext rfl (hflip p A j).symm
  -- a step along the boundary
  have hstep : ∀ d, F.edgeStep (!endColour d) (f d) = f (faceNext edge d) := by
    intro d
    obtain ⟨hee, hne, γ, hγ, h₀, h₁, hpath, ⟨ε, hε, hray⟩, ⟨ε', hε', hray'⟩, hside⟩ := hedge d
    set e := edge d with he
    have hc0 : ∀ τ ∈ Icc (0 : ℝ) 1, (τ, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨hτ, left_mem_Icc.2 zero_le_one⟩
    have hcont : ContinuousOn (fun τ => γ τ 0) (Icc (0 : ℝ) 1) :=
      hγ.comp (f := fun τ => (τ, (0 : ℝ))) (by fun_prop) hc0
    have hr : ∀ (p : Fin m) (j : ZMod 4) (l : Filter ℝ) (y : ℝ → S), Tendsto y l (𝓝 (pt p)) →
        (∀ᶠ t in l, ∃ r ∈ Ioo (0 : ℝ) 1, y t = ((c p).symm (r * Complex.I ^ j.val) : S)) →
        ∀ᶠ t in l, y t ∈ (dartChart F.isTransverse (q p)).chart.symm ''
          halfAxis (!endColour (p, j)) (π p j) := by
      intro p j l y hy hy'
      filter_upwards [hy.eventually (hhalf p (!endColour (p, j)) j), hy', hy.eventually
        ((dartChart F.isTransverse (q p)).chart.open_source.eventually_mem
          (dartChart F.isTransverse (q p)).mem_source)] with t h1 ⟨r, hr, e⟩ h2
      have hn : ‖(r : ℂ) * Complex.I ^ j.val‖ < 1 := by simp [abs_of_pos hr.1, hr.2]
      refine ⟨_, h1 ?_, (dartChart F.isTransverse (q p)).chart.left_inv h2⟩
      rw [e, (hball p _ hn).2]
      exact plane_ray hr.1 j
    have ht₀ : Tendsto (fun τ => γ τ 0) (𝓝[>] 0) (𝓝 (pt d.1)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one (α := ℝ)), ← h₀]
      exact ((hcont 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto
    have ht₁ : Tendsto (fun τ => γ τ 0) (𝓝[<] 1) (𝓝 (pt e.1)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT (zero_lt_one (α := ℝ)), ← h₁]
      exact ((hcont 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto
    have hray₀ := hr d.1 d.2 _ _ ht₀ (eventually_of_mem (Ioo_mem_nhdsGT hε) hray)
    have hray₁ := hr e.1 e.2 _ _ ht₁
      (eventually_of_mem (Ioo_mem_nhdsLT (show 1 - ε' < 1 by linarith)) hray')
    -- the two rays have one colour
    have hcol : endColour (e.1, e.2) = endColour d := by
      by_contra hcd
      obtain ⟨τ₀, hτ₀, hI₀⟩ := (hray₀.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      obtain ⟨τ₁, hτ₁, hI₁⟩ := (hray₁.and (Ioo_mem_nhdsLT zero_lt_one)).exists
      have hcr : ∀ τ ∈ Ioo (0 : ℝ) 1, γ τ 0 ∉ H.crossings := fun τ hτ hc =>
        (hpath τ hτ).2 ((hpt _).2 hc)
      have hmem : ∀ (D : H.Dart) A τ,
          γ τ 0 ∈ (dartChart F.isTransverse D.1).chart.symm '' halfAxis A D.2 →
            γ τ 0 ∈ H.circleUnion A := fun D A τ hτ =>
        CurveFrame.edgeArc_subset_circleUnion
          (CurveFrame.image_halfAxis_subset_edgeArc (F := F) D hτ)
      have := F.subset_circleUnion_of_isPreconnected (a := !endColour d)
        (isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self))
        (by rintro - ⟨τ, hτ, rfl⟩; exact (hpath τ hτ).1)
        (by rintro - ⟨τ, hτ, rfl⟩; exact hcr τ hτ)
        ⟨_, ⟨τ₀, hI₀, rfl⟩, hmem (f (d.1, d.2)) _ _ hτ₀⟩
      have hA := this ⟨τ₁, hI₁, rfl⟩
      have hB := hmem (f (e.1, e.2)) _ _ hτ₁
      refine hcr τ₁ hI₁ ((mem_crossings_iff (!endColour d)).2 ⟨hA, ?_⟩)
      rwa [Bool.eq_not.2 hcd] at hB
    have hnext : faceNext edge d = (e.1, flipSide (!endColour d) e.2) := by
      rw [← hcol]
      exact Prod.ext rfl (flipSide_eq e.2).2.2.symm
    have hne' : f (faceNext edge d) ≠ f d ∧
        f (faceNext edge d) ≠ H.flipDart (!endColour d) (f d) := by
      rw [show d = (d.1, d.2) from rfl, hflipA, hf.1.ne_iff, hf.1.ne_iff, hnext]
      constructor <;> intro hd <;> obtain ⟨hd₁, hd₂⟩ := Prod.ext_iff.1 hd
      · have h2 : ∀ i j : Fin 4, decide (i = 1 ∨ i = 3) = decide (j = 1 ∨ j = 3) →
            flipSide (!decide (j = 1 ∨ j = 3)) i ≠ j := by decide
        exact h2 e.2 d.2 hcol hd₂
      · refine hne (Prod.ext hd₁ ?_)
        exact (flipSide_flipSide (!endColour d) e.2).symm.trans
          ((congrArg (flipSide (!endColour d)) hd₂).trans (flipSide_flipSide (!endColour d) d.2))
    have hquad' : ∀ (d' : Fin m × ZMod 4) (y : ℝ → S), Tendsto y (𝓝[>] 0) (𝓝 (pt d'.1)) →
        (∀ s ∈ Ioc (0 : ℝ) 1, y s ∈ cornerSet (c d'.1) d'.2) →
        ∀ᶠ s in 𝓝[>] 0,
          (dartChart F.isTransverse (q d'.1)).chart (y s) ∈ openQuadrant (π d'.1 d'.2) := by
      intro d' y hy hy'
      filter_upwards [hy.eventually (hquad d'.1 d'.2), Ioc_mem_nhdsGT zero_lt_one] with s h1 hs
      obtain ⟨z, hz, e⟩ := hy' s hs
      refine h1 ?_
      rw [← e, (hball d'.1 z (mem_sector_iff.1 hz).1).2]
      exact (mem_sector_iff.1 hz).2
    have hlim : ∀ τ ∈ Icc (0 : ℝ) 1, Tendsto (γ τ) (𝓝[>] 0) (𝓝 (γ τ 0)) := fun τ hτ => by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact ((hγ.comp (f := fun s => (τ, s)) (by fun_prop) fun s hs => ⟨hτ, hs⟩) 0
        (left_mem_Icc.2 zero_le_one)).mono Ioc_subset_Icc_self |>.tendsto
    refine CurveFrame.edgeStep_eq_of_strip hγ h₀ h₁
      (fun τ hτ => ⟨(hpath τ hτ).1, fun hc => (hpath τ hτ).2 ((hpt _).2 hc)⟩) hray₀ ?_
      hne'.1 hne'.2 (fun s hs τ hτ hcu => ?_)
      (hquad' d (γ 0) (h₀ ▸ hlim 0 (left_mem_Icc.2 zero_le_one)) fun s hs => (hside s hs).1)
      (hquad' _ (γ 1) (show Tendsto (γ 1) _ (𝓝 (pt e.1)) from
        h₁ ▸ hlim 1 (right_mem_Icc.2 zero_le_one)) fun s hs => (hside s hs).2.1)
    · refine hray₁.mono fun τ hτ => ?_
      rw [hnext]
      show γ τ 0 ∈ (dartChart F.isTransverse (q e.1)).chart.symm ''
        halfAxis (!endColour d) (π e.1 (flipSide (!endColour d) e.2))
      rw [show π e.1 (flipSide (!endColour d) e.2) = flipSide (!endColour d) (π e.1 e.2) from
        hflip _ _ _, halfAxis_flipSide, ← hcol]
      exact hτ
    · have := ((hside s hs).2.2 τ hτ).2
      cases hA : !endColour d <;> rw [hA] at hcu
      exacts [this (Or.inr hcu), this (Or.inl hcu)]
  -- the corner is in the region of its dart
  have hcorner : ∀ d, cornerSet (c d.1) d.2 ⊆ H.regionSet (dartRegion F.isTransverse (f d)) ∧
      (cornerSet (c d.1) d.2).Nonempty := by
    intro d
    have hcon : IsPreconnected (cornerSet (c d.1) d.2) := by
      have hcv : Convex ℝ (sector d.2) := by
        rw [show sector d.2 = ball (0 : ℂ) 1 ∩
            Complex.orthonormalBasisOneI.repr.toLinearEquiv.toLinearMap ⁻¹' openQuadrant d.2 from
          Set.ext fun z => mem_sector_iff.trans (and_congr mem_ball_zero_iff.symm Iff.rfl)]
        exact (convex_ball _ _).inter ((convex_openQuadrant _).linear_preimage _)
      exact hcv.isPreconnected.image _ (continuous_subtype_val.comp_continuousOn
        ((c d.1).continuousOn_symm.mono fun z hz => by
          rw [(hchart d.1).1]; exact mem_ball_zero_iff.2 (mem_sector_iff.1 hz).1))
    have hcompl : cornerSet (c d.1) d.2 ⊆ H.complement := by
      rintro - ⟨z, hz, rfl⟩
      obtain ⟨hz1, hz2⟩ := mem_sector_iff.1 hz
      obtain ⟨hA, hB⟩ := (hchart d.1).2.2 z (mem_ball_zero_iff.2 hz1)
      obtain ⟨e₀, e₁⟩ := plane_apply z
      rintro (h | h)
      · exact hz2.2.ne' (by rw [e₁, hA.1 h, zero_mul])
      · exact hz2.1.ne' (by rw [e₀, hB.1 h, zero_mul])
    -- a point of the corner in the quadrant of the dart
    have ht : Tendsto (fun r : ℝ => (((c d.1).symm
        (plane.symm (r • quadrant d.2))) : S)) (𝓝[>] 0) (𝓝 (pt d.1)) := by
      have h0 : (0 : ℂ) ∈ (c d.1).target := by rw [(hchart d.1).1]; simp
      have hlin : Tendsto (fun r : ℝ => plane.symm (r • quadrant d.2)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((plane.symm.continuous.comp
          (continuous_id.smul continuous_const)).tendsto' 0 0 (by
            show plane.symm ((0 : ℝ) • quadrant d.2) = 0
            rw [zero_smul, plane.symm_apply_eq]
            ext i; fin_cases i <;> simp [plane_apply]))
      have := ((continuous_subtype_val.continuousAt.comp
        ((c d.1).continuousAt_symm h0)).tendsto.comp hlin)
      rwa [Function.comp_apply, (hchart d.1).2.1] at this
    have hsec : ∀ᶠ r in 𝓝[>] (0 : ℝ), plane.symm (r • quadrant d.2) ∈ sector d.2 := by
      have hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖plane.symm (r • quadrant d.2)‖ < 1 :=
        (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_norm.comp (plane.symm.continuous.comp
          (continuous_id.smul continuous_const))).tendsto' (0 : ℝ) 0 (by
            show ‖plane.symm ((0 : ℝ) • quadrant d.2)‖ = 0
            rw [zero_smul, norm_eq_zero, plane.symm_apply_eq]
            ext i; fin_cases i <;> simp [plane_apply]))).eventually (gt_mem_nhds one_pos)
      filter_upwards [hb, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
      refine mem_sector_iff.2 ⟨hr, ?_⟩
      rw [plane.apply_symm_apply]
      generalize d.2 = j
      fin_cases j <;> simp [openQuadrant, quadrant, hr0]
    obtain ⟨r, ⟨hr, hq'⟩, hsrc⟩ := ((hsec.and (ht.eventually (hquad d.1 d.2))).and (ht.eventually
      ((dartChart F.isTransverse (q d.1)).chart.open_source.eventually_mem
        (dartChart F.isTransverse (q d.1)).mem_source))).exists
    obtain ⟨hn, hq₂⟩ := mem_sector_iff.1 hr
    refine ⟨subset_regionSet_of_isPreconnected hcon hcompl ⟨_, hr, rfl⟩
      (mem_regionSet_dartRegion F.isTransverse (f d) hsrc
        (hq' (by rw [(hball d.1 _ hn).2]; exact hq₂))), _, _, hr, rfl⟩
  refine ⟨Equiv.ofBijective f hf, ⟨fun d hd => ?_, fun d hd => ?_, fun d => ?_, fun d => ?_,
    fun d => ?_⟩, fun _ => rfl, fun d => ?_, fun d => (hcorner d).1⟩
  · have := hstep d
    rw [hd] at this
    exact this.symm
  · have := hstep d
    rw [hd] at this
    exact this.symm
  · exact (hflipA true d.1 d.2).trans (congrArg (fun j => f (d.1, j)) (flipSide_eq d.2).1)
  · exact (hflipA false d.1 d.2).trans (congrArg (fun j => f (d.1, j)) (flipSide_eq d.2).2.1)
  -- the corners of the basepoint
  · obtain ⟨i₀, hi₀⟩ : w ∈ range H.base := hw ▸ rfl
    rw [hP d]
    show cornerSet (c d.1) d.2 ⊆ connectedComponentIn (univ \ _) w ↔
      ∃ i, H.base i ∈ H.regionSet (dartRegion F.isTransverse (f d))
    rw [hC]
    obtain ⟨hsub, x, hx⟩ := hcorner d
    refine ⟨fun hP' => ⟨i₀, ?_⟩, ?_⟩
    · rw [hi₀, regionSet_eq_connectedComponentIn (hsub hx), ← connectedComponentIn_eq (hP' hx)]
      exact mem_connectedComponentIn (hC ▸ ⟨mem_univ w, hwoff⟩)
    · rintro ⟨i, hi⟩
      rw [show H.base i = w from hw.subset (mem_range_self i)] at hi
      rwa [← regionSet_eq_connectedComponentIn hi]
  -- the ray of a corner starts along its edge
  · have ht : Tendsto (fun r : ℝ => (((c d.1).symm ((r : ℂ) * Complex.I ^ d.2.val)) : S)) (𝓝[>] 0)
        (𝓝 (pt d.1)) := by
      have h0 : (0 : ℂ) ∈ (c d.1).target := by rw [(hchart d.1).1]; simp
      have hlin : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I ^ d.2.val) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((Complex.continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp))
      have := ((continuous_subtype_val.continuousAt.comp
        ((c d.1).continuousAt_symm h0)).tendsto.comp hlin)
      rwa [Function.comp_apply, (hchart d.1).2.1] at this
    filter_upwards [ht.eventually (hhalf d.1 (!endColour d) d.2), ht.eventually
      ((dartChart F.isTransverse (q d.1)).chart.open_source.eventually_mem
        (dartChart F.isTransverse (q d.1)).mem_source),
      Ioo_mem_nhdsGT zero_lt_one] with r h1 h2 hr
    have hn : ‖(r : ℂ) * Complex.I ^ d.2.val‖ < 1 := by simp [abs_of_pos hr.1, hr.2]
    refine CurveFrame.image_halfAxis_subset_edgeArc (F := F) (f d) ⟨_, h1 ?_,
      (dartChart F.isTransverse (q d.1)).chart.left_inv h2⟩
    rw [(hball d.1 _ hn).2]
    exact plane_ray hr.1 d.2

end FloerAnalysis.BDC

end
