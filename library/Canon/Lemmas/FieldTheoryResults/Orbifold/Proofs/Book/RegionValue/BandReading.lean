/-
A filling of the handlebody by a band read as the rounded handlebody.
-/
import Canon.Homfly.GraphBasis.Proofs.Closing.Outside
import Canon.Lemmas.Bordism.GluingDomains
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Rounded

/-!
# A band on the handlebody

The model handlebody glued to a bordism that is read in space as the band between its surface and
that of the rounded handlebody, continuing its collar, is read as the rounded handlebody: inside
the reading is an oriented local diffeomorphism onto the open rounded handlebody.

## Main results

* `FieldTheoryResults.Orbifold.exists_bandReading`: the reading.
-/

open Set Filter Function Topology BordismB RibbonGraphB
open scoped Manifold ContDiff Topology
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace Model.openSolid
  Model.solid)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-- The open handlebody is inside the open rounded one. -/
theorem solid_subset_openRounded : Model.solid g ⊆ openRounded g := fun p hp => by
  rw [openRounded_eq, mem_ofPred_eq, planeRounded_eq]
  exact (half_pos (Canon.StandardCollar.level_spec g).1).trans_le hp

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {X : Type} [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold J ∞ X]

omit [IsManifold I ∞ M] [IsManifold J ∞ X] in
/-- A map that is a local diffeomorphism after a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_of_comp {f : M → X} {w : M} (hf : IsLocalDiffeomorphAt I J ∞ f w)
    {j : X → ℝ × ℝ × ℝ} {k : M → ℝ × ℝ × ℝ}
    (hk : IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ k w) (e : j ∘ f =ᶠ[𝓝 w] k) :
    IsLocalDiffeomorphAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j (f w) := by
  have hw : hf.localInverse (f w) = w := hf.localInverse_left_inv hf.localInverse_mem_target
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (f := k ∘ hf.localInverse) ?_ ?_
  · exact hf.localInverse_isLocalDiffeomorphAt.comp _ _ (by rw [hw]; exact hk)
  · have hc := hf.localInverse_contMDiffAt.continuousAt.tendsto
    rw [hw] at hc
    filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
      hc.eventually e] with x hx hx'
    rw [comp_apply, hf.localInverse_right_inv hx] at hx'
    exact hx'.symm

/-- Orientation is kept by a map that keeps it after an oriented local diffeomorphism. -/
theorem preservesAt_of_comp {f : M → X} {w : M} (hf : IsLocalDiffeomorphAt I J ∞ f w)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J X}
    {o'' : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (hfo : o.PreservesAt o' f w)
    {j : X → ℝ × ℝ × ℝ} {k : M → ℝ × ℝ × ℝ} (hj : MDifferentiableAt J 𝓘(ℝ, ℝ × ℝ × ℝ) j (f w))
    (hk : o.PreservesAt o'' k w) (e : j ∘ f =ᶠ[𝓝 w] k) : o'.PreservesAt o'' j (f w) :=
  Manifold.Orientation.PreservesAt.of_comp_right hfo (hk.congr_of_eventuallyEq e.symm) hj
    (hf.mdifferentiableAt (by simp))

variable {S' : BordismB.ClosedOrientedManifold 2} {W : BordismB (Model.surface g) S'}
  {V : BordismB (BordismB.ClosedOrientedManifold.empty 2) S'}
  {j₁ : (Model.bordism g).carrier → V.carrier} {j₂ : W.carrier → V.carrier}

/-- **The reading of the handlebody with the band.** -/
theorem exists_bandReading (h : BordismB.IsGluing (Model.bordism g) W V j₁ j₂)
    {b : W.carrier → ℝ × ℝ × ℝ} (hbi : Injective b)
    (hb : ∀ w ∈ (𝓡∂ (2 + 1)).interior W.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ b w ∧
        W.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) b w)
    (hbr : b '' (W.outCollar '' {p | p.1.1 0 = 0})ᶜ = openRounded g \ Model.openSolid g)
    (hseam : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ y, b (W.inCollar (Manifold.halfLineMk s, y)) =
      SkeinStructure.GraphBasis.Model.bicollar g (s, y)) :
    ∃ j : V.carrier → ℝ × ℝ × ℝ,
      (∀ x ∈ (𝓡∂ (2 + 1)).interior V.carrier,
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j x ∧
          V.orientation.PreservesAt
            (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j x) ∧
      InjOn j ((𝓡∂ (2 + 1)).interior V.carrier) ∧
      j '' (𝓡∂ (2 + 1)).interior V.carrier = openRounded g ∧
      (∀ w, j (j₁ w) = Model.toSpace g w) ∧ ∀ w, j (j₂ w) = b w := by
  classical
  set β := SkeinStructure.GraphBasis.Model.bicollar g
  have hcov : ∀ x, (∃ w, j₁ w = x) ∨ ∃ w, j₂ w = x := fun x =>
    h.range_union.symm.subset (mem_univ x)
  let j : V.carrier → ℝ × ℝ × ℝ := fun x =>
    if hx : ∃ w, j₁ w = x then (Model.toSpace g) hx.choose else b ((hcov x).resolve_left hx).choose
  have hout : ∀ t y, 0 ≤ t → (Model.toSpace g) ((Model.bordism g).outCollar (Manifold.halfLineMk t, y)) =
      β (-t, y) := fun t y ht =>
    SkeinStructure.GraphBasis.Model.toSpace_outCollar_halfLineMk g ht y
  have hj₁ : ∀ w, j (j₁ w) = (Model.toSpace g) w := fun w => by
    have hx : ∃ w', j₁ w' = j₁ w := ⟨w, rfl⟩
    simp only [j, dif_pos hx, h.injective_left hx.choose_spec]
  have hj₂ : ∀ w, j (j₂ w) = b w := fun w => by
    by_cases hx : ∃ w', j₁ w' = j₂ w
    · obtain ⟨w', e⟩ := id hx
      obtain ⟨y, rfl, rfl⟩ := (h.eq_iff _ _).1 e
      rw [← e, hj₁, hout 0 y le_rfl, neg_zero, hseam.self_of_nhdsWithin self_mem_Ici y]
    · simp only [j, dif_neg hx, h.injective_right ((hcov (j₂ w)).resolve_left hx).choose_spec]
  -- the points inside
  have hTmem : ∀ w, w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} →
      (Model.toSpace g) w ∈ Model.openSolid g := fun w hw => by
    by_contra hn
    obtain ⟨y, hy⟩ := SkeinStructure.GraphBasis.Model.solid_diff_openSolid_subset g
      ⟨(SkeinStructure.GraphBasis.Model.range_toSpace g).subset (mem_range_self w), hn⟩
    refine hw ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
      SkeinStructure.GraphBasis.Model.injective_toSpace g ?_⟩
    rw [hout 0 y le_rfl, neg_zero]
    exact hy
  obtain ⟨ε, hε, hend⟩ := h.exists_outCollar
  have hin : ∀ x, x ∈ (𝓡∂ (2 + 1)).interior V.carrier ↔
      x ∉ j₂ '' (W.outCollar '' {p | p.1.1 0 = 0}) := fun x => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, V.boundary_eq, image_image, not_congr]
    constructor
    · rintro (⟨⟨-, p⟩, -⟩ | ⟨p, hp, rfl⟩)
      · exact isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 2).carrier) p
      · exact ⟨p, hp, hend p ((show p.1.1 0 = 0 from hp).trans_lt hε)⟩
    · rintro ⟨p, hp, rfl⟩
      exact Or.inr ⟨p, hp, (hend p ((show p.1.1 0 = 0 from hp).trans_lt hε)).symm⟩
  -- the reading is injective
  have hji : InjOn j ((𝓡∂ (2 + 1)).interior V.carrier) := by
    have key : ∀ w w', j₂ w' ∈ (𝓡∂ (2 + 1)).interior V.carrier → (Model.toSpace g) w = b w' →
        j₁ w = j₂ w' := fun w w' hi e => by
      have hw : w ∈ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} := by
        by_contra hw
        exact ((hbr.subset ⟨w', fun hm => (hin _).1 hi ⟨w', hm, rfl⟩, rfl⟩).2
          (e ▸ hTmem w hw))
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
      obtain rfl : t = Manifold.halfLineMk 0 :=
        congrArg Prod.fst (Manifold.eq_halfLineMk_zero_prod (p := (t, y)) ht)
      refine (h.eq_iff _ _).2 ⟨y, rfl, hbi ?_⟩
      rw [← e, hout 0 y le_rfl, neg_zero, hseam.self_of_nhdsWithin self_mem_Ici y]
    intro x hx x' hx' e
    rcases hcov x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> rcases hcov x' with ⟨w', rfl⟩ | ⟨w', rfl⟩
    · rw [hj₁, hj₁] at e
      rw [SkeinStructure.GraphBasis.Model.injective_toSpace g e]
    · rw [hj₁, hj₂] at e
      exact key w w' hx' e
    · rw [hj₂, hj₁] at e
      exact (key w' w hx e.symm).symm
    · rw [hj₂, hj₂] at e
      rw [hbi e]
  -- it is onto
  have hjr : j '' (𝓡∂ (2 + 1)).interior V.carrier = openRounded g := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hcov x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hj₁]
        exact solid_subset_openRounded
          ((SkeinStructure.GraphBasis.Model.range_toSpace g).subset (mem_range_self w))
      · rw [hj₂]
        exact (hbr.subset ⟨w, fun hm => (hin _).1 hx ⟨w, hm, rfl⟩, rfl⟩).1
    · intro hp
      by_cases hs : p ∈ Model.openSolid g
      · obtain ⟨w, rfl⟩ := (SkeinStructure.GraphBasis.Model.range_toSpace g).symm.subset
          (SkeinStructure.GraphBasis.Model.openSolid_subset_solid g hs)
        refine ⟨j₁ w, (hin _).2 ?_, hj₁ w⟩
        rintro ⟨w', ⟨q, hq, rfl⟩, e⟩
        obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 e.symm
        rw [hout 0 y le_rfl, neg_zero] at hs
        exact SkeinStructure.GraphBasis.Model.bicollar_zero_notMem g y hs
      · obtain ⟨w, hw, rfl⟩ := hbr.symm.subset ⟨hp, hs⟩
        exact ⟨j₂ w, (hin _).2 fun ⟨w', hw', e⟩ => hw (h.injective_right e ▸ hw'), hj₂ w⟩
  refine ⟨j, fun x hx => ?_, hji, hjr, hj₁, hj₂⟩
  -- off the seam in the handlebody
  have left : ∀ w, w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j (j₁ w) ∧
        V.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j (j₁ w) := by
    intro w hw
    have hl := h.isLocalDiffeomorphAt_left w hw
    have hk := SkeinStructure.GraphBasis.Model.isLocalDiffeomorphAt_toSpace g (hTmem w hw)
    rw [SkeinStructure.GraphBasis.Model.ofSpace_toSpace] at hk
    have hd := isLocalDiffeomorphAt_of_comp (j := j) hl hk (Eventually.of_forall hj₁)
    exact ⟨hd, preservesAt_of_comp hl (h.preservesAt_left w hw) (hd.mdifferentiableAt (by simp))
      (SkeinStructure.GraphBasis.Model.preserves_toSpace g w) (Eventually.of_forall hj₁)⟩
  -- off the seam in the band
  have right : ∀ w, j₂ w ∈ (𝓡∂ (2 + 1)).interior V.carrier →
      w ∉ W.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j (j₂ w) ∧
        V.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j (j₂ w) := by
    intro w hi hw
    have hl := h.isLocalDiffeomorphAt_right w hw
    obtain ⟨hk, hko⟩ := hb w (by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, W.boundary_eq]
      rintro (h' | h')
      exacts [hw h', (hin _).1 hi ⟨w, h', rfl⟩])
    have hd := isLocalDiffeomorphAt_of_comp (j := j) hl hk (Eventually.of_forall hj₂)
    exact ⟨hd, preservesAt_of_comp hl (h.preservesAt_right w hw) (hd.mdifferentiableAt (by simp))
      hko (Eventually.of_forall hj₂)⟩
  -- at the seam
  have seam : ∀ y, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j
        (BordismB.bicollar (Model.bordism g) W j₁ j₂ (0, y)) ∧
      V.orientation.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j
        (BordismB.bicollar (Model.bordism g) W j₁ j₂ (0, y)) := by
    intro y
    set B := BordismB.bicollar (Model.bordism g) W j₁ j₂
    obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hseam
    have hnear : j ∘ B =ᶠ[𝓝 (0, y)] β := by
      filter_upwards [(continuous_fst.tendsto ((0 : ℝ), y)).eventually (Iio_mem_nhds hδ)]
        with q hq
      by_cases hs : q.1 ≤ 0
      · show j (B q) = β q
        rw [show B q = _ from if_pos hs, hj₁, hout _ _ (neg_nonneg.2 hs), neg_neg]
      · show j (B q) = β q
        rw [show B q = _ from if_neg hs, hj₂]
        exact hδs ⟨(not_le.1 hs).le, hq⟩ q.2
    have hl := h.isLocalDiffeomorphAt_bicollar y
    have hd := isLocalDiffeomorphAt_of_comp hl
      (SkeinStructure.GraphBasis.Model.isLocalDiffeomorph_bicollar g (0, y)) hnear
    refine ⟨hd, (Manifold.Orientation.preservesAt_or_neg _ _
      (hd.mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun hneg => ?_⟩
    -- just inside the handlebody the orientation is kept
    have hev : ∀ᶠ t : ℝ in 𝓝 0, (V.orientation).PreservesAt
        (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j (B (t, y)) :=
      ((hl.contMDiffAt.continuousAt.comp (f := fun t : ℝ => (t, y))
        (continuous_id.prodMk continuous_const).continuousAt).eventually
          (hneg.eventually (hd.contMDiffAt.of_le (by simp))) :)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hrt : (-(r / 2) : ℝ) ≤ 0 := by linarith
    have hbad := hball (show dist (-(r / 2)) 0 < r by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    rw [show B (-(r / 2), y) = _ from if_pos hrt] at hbad
    refine (left _ ?_).2.not_neg hbad
    rintro ⟨p, hp, e⟩
    have hcoord : (Manifold.halfLineMk (- -(r / 2))).1 0 = r / 2 :=
      (Manifold.halfLineCoord_mk_of_nonneg (by linarith)).trans (neg_neg _)
    have hp' : p.1.1 0 = 0 := hp
    rw [(Model.bordism g).injective_outCollar e, hcoord] at hp'
    linarith
  rcases hcov x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
      obtain rfl : t = Manifold.halfLineMk 0 :=
        congrArg Prod.fst (Manifold.eq_halfLineMk_zero_prod (p := (t, y)) ht)
      have hsy := seam y
      simpa [BordismB.bicollar] using hsy
    · exact left w hw
  · by_cases hw : w ∈ W.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨t, y⟩, ht, rfl⟩ := hw
      obtain rfl : t = Manifold.halfLineMk 0 :=
        congrArg Prod.fst (Manifold.eq_halfLineMk_zero_prod (p := (t, y)) ht)
      have e := (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
      have hsy := seam y
      rw [← e]
      simpa [BordismB.bicollar] using hsy
    · exact right w hx hw

end FieldTheoryResults.Orbifold

end
