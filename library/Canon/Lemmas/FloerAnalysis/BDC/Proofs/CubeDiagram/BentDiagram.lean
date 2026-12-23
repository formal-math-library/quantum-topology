/-
The Heegaard diagrams of the smoothings of a layout on one surface.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Curves
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.SameUpper
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.BentLayout
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripDiagram

/-!
# The diagrams of the smoothings

Smoothing crossings of a layout keeps the upper arcs, so the surface over the equator and the
upper circles.  The lower circles stay as well, except that at each smoothed crossing the circle
over the under strand goes over the bent chord.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_alpha_cross`: the circle over the under strand.
* `FloerAnalysis.BDC.StripLayout.exists_smoothed_diagram`: the diagrams of the smoothings.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X} {α β : Fin g → Circle → Y}

/-- The points of the cover over the under strand of a crossing. -/
def crossCircle (π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (x : X) : Set Y :=
  π ⁻¹' (L.stripPoint x '' lowerArc (L.turn x) (.cross : LowerRole (L.num x)))

omit [T2Space Y] in
theorem stripPoint_image (x : X) (S : Set ℂ) :
    L.stripPoint x '' S = equatorPoint '' (L.place x '' S) :=
  (image_image equatorPoint (L.place x) S).symm

theorem lowerIdx_cross_ne (root x : X) : L.lowerIdx ⟨x, .cross⟩ ≠ L.rootLower root ∧
    L.lowerIdx ⟨x, .cross⟩ ∉ L.lowerDiscs := by
  constructor
  · intro h
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
    simp at h'
  · rintro ⟨x', h⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
    simp at h'

omit [T2Space Y] in
/-- One of the circles lies over the under strand of each crossing. -/
theorem exists_alpha_cross (hover : L.IsOverLayout π root α β) (x : X) :
    ∃ a, range (α a) = L.crossCircle π x := by
  obtain ⟨⟨σ, Δ, -, hα⟩, -⟩ := hover
  refine ⟨σ.symm ⟨_, (L.lowerIdx_cross_ne root x).1⟩, ?_⟩
  have h := hα.range_eq (σ.symm ⟨_, (L.lowerIdx_cross_ne root x).1⟩)
    (by rw [σ.apply_symm_apply]; exact (L.lowerIdx_cross_ne root x).2)
  rw [h, σ.apply_symm_apply, crossCircle, L.stripPoint_image, ← L.lower_eq]

omit [T2Space Y] in
/-- The circles lie over the equator. -/
theorem range_subset_equator (hover : L.IsOverLayout π root α β) :
    (∀ a, range (α a) ⊆ π ⁻¹' equator) ∧ ∀ b, range (β b) ⊆ π ⁻¹' equator := by
  obtain ⟨⟨σ, Δ, -, hα⟩, σ', Δ', -, hβ⟩ := hover
  have key : ∀ (A : Set ℂ), π ⁻¹' (equatorPoint '' A) ⊆ π ⁻¹' equator := fun A => preimage_mono
    (image_subset_iff.2 fun z _ => equatorPoint_mem_equator z)
  constructor
  · intro a
    by_cases h : (σ a).1 ∈ L.lowerDiscs
    exacts [(hα.range_subset a h).trans (key _), (hα.range_eq a h).le.trans (key _)]
  · intro b
    by_cases h : (σ' b).1 ∈ L.upperDiscs
    exacts [(hβ.range_subset b h).trans (key _), (hβ.range_eq b h).le.trans (key _)]

variable {y : ℝ} (hy : y ∈ Ioo (-(2 / 5)) 0)

/-- **The diagram of a smoothing.**  In any double cover branched along the smoothed data with
bent chords, the surface over the equator is that of the layout, and there the circles are the
old ones but for those over the under strands of the smoothed crossings, which go over the bent
chords. -/
theorem exists_smoothed_diagram (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hover : L.IsOverLayout π root α β) (v : X → Option Bool) {Y' : Type*} [TopologicalSpace Y']
    [T2Space Y'] [Nonempty Y'] {π' : Y' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ' : IsDoubleBranchedCover π' (L.smoothedData hy v fun _ => true).carrier) :
    ∃ (T : Y → Y') (a b : Fin g → Circle → Y'),
      ContinuousOn T (π ⁻¹' equator) ∧ InjOn T (π ⁻¹' equator) ∧
      T '' (π ⁻¹' equator) = π' ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
        π' ⁻¹' range (ClosedBall.hemisphere (n := 3) 1) ∧
      IsHeegaardDiagram g (π' ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)))
        (π' ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) a b ∧
      (∀ i, range (b i) = T '' range (β i)) ∧
      (∀ i, (∀ x, v x ≠ none → range (α i) ≠ L.crossCircle π x) →
        range (a i) = T '' range (α i)) ∧
      ∀ i x c, v x = some c → range (α i) = L.crossCircle π x →
        range (a i) = T '' (π ⁻¹' (L.stripPoint x '' bentChord y c)) := by
  classical
  set D' := L.smoothedData hy v fun _ => true
  obtain ⟨T, hTc, hTi, hTim, hT⟩ :=
    BridgeData.exists_equatorMap (D := L.data) (D' := D') rfl rfl hπ hπ'
  have hTpre : ∀ A : Set ℂ, T '' (π ⁻¹' (equatorPoint '' A)) = π' ⁻¹' (equatorPoint '' A) := by
    intro A
    have hA : equatorPoint '' A ⊆ equator := image_subset_iff.2 fun z _ => equatorPoint_mem_equator z
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [mem_preimage, hT p (hA hp)]
      exact hp
    · obtain ⟨p, hp, rfl⟩ := hTim.ge (hA hw)
      exact ⟨p, by rwa [mem_preimage, hT p hp] at hw, rfl⟩
  obtain ⟨hαeq, hβeq⟩ := L.range_subset_equator hover
  have hemb : ∀ γ : Circle → Y, IsEmbedding γ → range γ ⊆ π ⁻¹' equator →
      IsEmbedding (T ∘ γ) := fun γ hγ hsub =>
    ((hTc.comp_continuous hγ.continuous fun u => hsub (mem_range_self u)).isClosedEmbedding
      fun u w e => hγ.injective
        (hTi (hsub (mem_range_self u)) (hsub (mem_range_self w)) e)).isEmbedding
  obtain ⟨⟨σ, Δ, hΔ, hα⟩, σ', Δ', hu, hβ⟩ := id hover
  obtain ⟨Δn, f, hln, hf⟩ := L.exists_isLaminar_gapDiscs root (A := D'.lower)
    (fun x r => smoothArc (L.turn x) y (v x) true r)
    (fun x r => L.smoothedLower_idx y v (fun _ => true) x r)
    (fun x r => smoothArc_subset_strip hy _ _ r)
    (fun x r => by
      rcases hv : v x with _ | c
      · rw [smoothArc_none]
        exact lowerArc_gapDisc r
      · by_cases hr : r = .cross ∨ r = .gap
        · exact Or.inr (smoothArc_subset_gapDisc hy c true hr)
        · rw [not_or] at hr
          rw [smoothArc_of_ne _ _ _ hr.1 hr.2]
          exact lowerArc_gapDisc r)
    (fun x => by
      refine ⟨⟨_, (isArc_smoothArc hy (v x) true .gap).left_mem⟩, ?_⟩
      rcases hv : v x with _ | c
      · rw [smoothArc_none]
        intro z hz
        obtain ⟨h0, h1, h2⟩ := mem_lowerArc_gap.1 hz
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [gapSides] <;> linarith
      · exact smoothArc_subset_gapDisc hy c true (Or.inr rfl))
    (by rw [smoothArc_of_ne _ _ _ (by simp) (by simp)]; exact disjoint_leg_three_gapDisc)
  have hrim : ∀ x, Δn (L.lowerIdx ⟨x, .gap⟩) '' {w | ‖(w : ℂ)‖ = 1} =
      Δ (L.lowerIdx ⟨x, .gap⟩) '' {w | ‖(w : ℂ)‖ = 1} := fun x => by
    rw [(hf x).2, L.image_placedDisc_sphere (hf x).1, hΔ]
  have hy₀ : ∀ a, (σ a).1 ∈ L.lowerDiscs →
      ∃ w, π' (T (α a 1)) = equatorPoint (Δn (σ a).1 (rimPoint w)) := fun a ha => by
    obtain ⟨x, hx⟩ := id ha
    have hmem := hα.range_subset a ha (mem_range_self 1)
    rw [← hx, ← hrim x] at hmem
    obtain ⟨_, ⟨q, hq, rfl⟩, e⟩ := hmem
    obtain ⟨w, rfl⟩ := range_rimPoint.ge hq
    exact ⟨w, by rw [hT _ (hαeq a (mem_range_self 1)), ← e, ← hx]⟩
  obtain ⟨γ, hγ, -⟩ := D'.exists_areOverArcs hπ' (ε := -1) (ε' := 1) (by decide) D'.isArc_lower
    D'.disjoint_lower D'.points_eq_lower D'.hemisphere_neg_one_mem_carrier_iff hln σ
    (fun a => T (α a 1)) hy₀
  let changed : Fin g → Prop := fun a => ∃ x, v x ≠ none ∧ (σ a).1 = L.lowerIdx ⟨x, .cross⟩
  let a' : Fin g → Circle → Y' := fun a => if changed a then γ a else T ∘ α a
  have hα' : AreOverArcs π' D'.lower (L.rootLower root) L.lowerDiscs Δn σ a' := by
    refine ⟨fun a => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · show IsEmbedding (if changed a then γ a else T ∘ α a)
      split_ifs
      exacts [hγ.isEmbedding a, hemb _ (hα.isEmbedding a) (hαeq a)]
    · show range (if changed a then γ a else T ∘ α a) = _
      split_ifs with hc
      · exact hγ.range_eq a ha
      · rw [range_comp, hα.range_eq a ha, hTpre]
        obtain ⟨⟨x, r⟩, hxr⟩ := L.lowerIdx.surjective (σ a).1
        show _ = π' ⁻¹' (equatorPoint '' L.smoothedLower y v (fun _ => true) (σ a).1)
        rw [← hxr, L.smoothedLower_none]
        by_cases hvx : v x = none
        · exact Or.inl hvx
        · exact Or.inr ⟨fun h => hc ⟨x, hvx, by rw [← hxr, h]⟩,
            fun h => ha ⟨x, by rw [← hxr, h]⟩⟩
    · show range (if changed a then γ a else T ∘ α a) ⊆ _
      split_ifs with hc
      · exact hγ.range_subset a ha
      · obtain ⟨x, hx⟩ := id ha
        rw [range_comp]
        refine (image_mono (hα.range_subset a ha)).trans ?_
        rw [hTpre, ← hx, hrim]
  have hβ' : AreOverArcs π' D'.upper (L.rootUpper root) L.upperDiscs Δ' σ' fun b => T ∘ β b :=
    ⟨fun b => hemb _ (hβ.isEmbedding b) (hβeq b),
      fun b hb => by rw [range_comp, hβ.range_eq b hb, hTpre]; rfl,
      fun b hb => by
        rw [range_comp]
        exact (image_mono (hβ.range_subset b hb)).trans (hTpre _).le⟩
  refine ⟨T, a', fun b => T ∘ β b, hTc, hTi, hTim.trans (inter_comm _ _),
    D'.isHeegaardDiagram hπ' hln hα' hu hβ', fun i => range_comp _ _,
    fun i hi => ?_, fun i x c hvx hix => ?_⟩
  · show range (if changed i then γ i else T ∘ α i) = _
    split_ifs with hc
    · obtain ⟨x, hvx, hx⟩ := hc
      refine absurd ?_ (hi x hvx)
      rw [hα.range_eq i (hx ▸ (L.lowerIdx_cross_ne root x).2), hx, L.lower_eq,
        crossCircle, L.stripPoint_image]
    · exact range_comp _ _
  · have hx : (σ i).1 = L.lowerIdx ⟨x, .cross⟩ := by
      have h0 : L.stripPoint x 0 ∈ L.stripPoint x '' lowerArc (L.turn x)
          (.cross : LowerRole (L.num x)) :=
        mem_image_of_mem _ (mem_lowerArc_cross.2 (by norm_num))
      obtain ⟨p, hp⟩ : ∃ p, π p = L.stripPoint x 0 := by
        by_cases hB : L.stripPoint x 0 ∈ L.data.carrier
        · exact (existsUnique_of_mem hπ hB).exists
        · obtain ⟨-, U, hxU, -, -, H, hH⟩ := hπ.1 _ hB
          exact ⟨(H.symm (⟨_, hxU⟩, 0) : Y), by rw [← hH, H.apply_symm_apply]⟩
      have hmem : p ∈ range (α i) := hix.ge (show π p ∈ _ from hp ▸ h0)
      by_cases hd : (σ i).1 ∈ L.lowerDiscs
      · obtain ⟨x', hx'⟩ := id hd
        have := hα.range_subset i hd hmem
        rw [← hx', hΔ x', mem_preimage, hp] at this
        obtain ⟨-, ⟨z, hz, rfl⟩, e⟩ := this
        obtain ⟨rfl, rfl⟩ := L.place_inj (gapDisc_subset_strip hz.1) (mem_strip_of_small (by simp))
          (equatorPoint_injective e)
        exact absurd hz (disjoint_left.1 (disjoint_lowerArc_gapRim (e := L.turn x')
          (.cross : LowerRole (L.num x'))) (mem_lowerArc_cross.2 (by norm_num)))
      · rw [hα.range_eq i hd, mem_preimage, hp] at hmem
        obtain ⟨r, hr, hz⟩ := L.lower_cases (mem_strip_of_small (by simp))
          (equatorPoint_injective.mem_set_image.1 hmem)
        by_contra hne
        have hd' := L.data.disjoint_lower hne
        rw [hr] at hd'
        simp only [L.lower_eq] at hd'
        exact disjoint_left.1 hd' (mem_image_of_mem _ hz)
          (mem_image_of_mem _ (mem_lowerArc_cross.2 (by norm_num)))
    have hc : changed i := ⟨x, by simp [hvx], hx⟩
    show range (if changed i then γ i else T ∘ α i) = _
    rw [if_pos hc, hγ.range_eq i (hx ▸ (L.lowerIdx_cross_ne root x).2), hx,
      L.stripPoint_image, hTpre]
    show π' ⁻¹' (equatorPoint '' L.smoothedLower y v (fun _ => true) _) = _
    rw [L.smoothedLower_idx, hvx]
    rfl

end FloerAnalysis.BDC.StripLayout
