/-
Free stabilisation of a pointed diagram at a further point.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.FingerDiffeo

/-!
# Free stabilisation

A free disc at a point `p` of a pointed diagram is a disc about `p` whose part of radius two meets
neither the circles, nor the basepoints, nor the other further points.  The two circles of radius
one about `± 1 / 2` in such a disc give the free stabilisation: the centre becomes a new
basepoint, in the lens, and `p` is replaced among the further points by the points at `± 1`.  The
result does not depend on the disc, up to diffeomorphisms of diagrams.

## Main results

* `FloerAnalysis.BP.IsFreeDisc`, `FloerAnalysis.BP.IsFreeDisc.stabilised`: the diagram.
* `FloerAnalysis.BP.IsFreeDisc.exists_within`: free discs in any neighbourhood of the point.
* `FloerAnalysis.BP.IsFreeDisc.areDiffeomorphic`: independence of the disc.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The points that a free disc at `p` avoids: the circles, the basepoints and the further points
other than `p`. -/
def obstacles (D : PointedDiagram) (Z : Set D.Surface) (p : D.Surface) : Set D.Surface :=
  (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ (Z \ {p})

/-- A disc `ψ` on `O` is free at the point `p` of the diagram with further points `Z`: it has
centre `p`, and its closed disc of radius two misses what a free disc avoids. -/
structure IsFreeDisc (D : PointedDiagram) (Z : Set D.Surface) (p : D.Surface)
    (ψ : ℂ → D.Surface) (O : Set ℂ) : Prop where
  finite : Z.Finite
  isDisc : IsDisc ψ O
  subset : closedBall (0 : ℂ) 2 ⊆ O
  centre : ψ 0 = p
  avoids : Disjoint (ψ '' closedBall (0 : ℂ) 2) (obstacles D Z p)

namespace IsFreeDisc

variable {D : PointedDiagram} {Z : Set D.Surface} {p : D.Surface} {ψ : ℂ → D.Surface} {O : Set ℂ}

/-- A point of the closed disc of radius two is none of the points that a free disc avoids. -/
theorem notMem (h : IsFreeDisc D Z p ψ O) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 2) :
    ψ z ∉ obstacles D Z p :=
  disjoint_left.1 h.avoids (mem_image_of_mem ψ hz)

/-- What a free disc avoids is closed. -/
theorem isClosed_obstacles (h : IsFreeDisc D Z p ψ O) : IsClosed (obstacles D Z p) := by
  refine ((IsClosed.union ?_ ?_).union (finite_range D.w).isClosed).union
    (h.finite.sdiff).isClosed
  · exact isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
  · exact isClosed_iUnion_of_finite fun i =>
      (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed

/-- A round circle of the disc misses what a free disc avoids. -/
theorem disjoint_range (h : IsFreeDisc D Z p ψ O) {c : ℂ} (hc : ‖c‖ = 1 / 2) {A : Set D.Surface}
    (hA : A ⊆ obstacles D Z p) : Disjoint (range (discCircle ψ c)) A := by
  rw [range_discCircle]
  exact (h.avoids.mono_left (image_mono (ball_half_subset hc).2.1)).mono_right hA

/-- A free disc is a finger disc. -/
theorem isFingerDisc (h : IsFreeDisc D Z p ψ O) : IsFingerDisc D (Z \ {p}) ψ O where
  finite := h.finite.sdiff
  isDisc := h.isDisc
  subset := h.subset
  avoids := h.avoids.mono_right (union_subset (union_subset
    (fun _ hx => Or.inl (Or.inl (Or.inr hx))) fun _ hx => Or.inl (Or.inr hx)) fun _ hx => Or.inr hx)
  avoids_lower := (h.avoids.mono_left (image_mono (closedBall_subset_closedBall'
    (by simp; norm_num)))).mono_right fun _ hx => Or.inl (Or.inl (Or.inl hx))
  tip := fun hx => h.notMem (by simp) (Or.inl (Or.inl (Or.inl hx)))
  transverse i s t hst := absurd (show D.lower i s ∈ range (D.lower i) from ⟨s, rfl⟩)
    (disjoint_left.1 (h.disjoint_range (c := 1 / 2) (by simp) fun x hx =>
      Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))) ⟨t, hst.symm⟩)

/-- The centre lies on neither of the two circles. -/
theorem centre_notMem_range (h : IsFreeDisc D Z p ψ O) {c : ℂ} (hc : ‖c‖ = 1 / 2) :
    ψ 0 ∉ range (discCircle ψ c) :=
  h.isFingerDisc.centre_notMem_range hc

/-- The two circles and the new basepoint of the free stabilisation. -/
abbrev pairData (h : IsFreeDisc D Z p ψ O) : PairData D :=
  h.isFingerDisc.pairData

/-- The free stabilisation of the diagram in the free disc. -/
abbrev stabilised (h : IsFreeDisc D Z p ψ O) : PointedDiagram :=
  h.pairData.addPair

end IsFreeDisc

/-- The further points of the free stabilisation in the disc `ψ` at `p`. -/
def newPoints {S : Type*} (ψ : ℂ → S) (Z : Set S) (p : S) : Set S :=
  {ψ 1, ψ (-1)} ∪ (Z \ {p})

namespace IsFreeDisc

variable {D : PointedDiagram} {Z : Set D.Surface} {p : D.Surface} {ψ ψ' : ℂ → D.Surface}
  {O O' : Set ℂ}

/-- The lower circles of the free stabilisation. -/
theorem range_lower (h : IsFreeDisc D Z p ψ O) :
    range (range ∘ h.stabilised.lower) =
      insert (range (discCircle ψ (-(1 / 2)))) (range (range ∘ D.lower)) :=
  h.isFingerDisc.range_lower

/-- The upper circles of the free stabilisation. -/
theorem range_upper (h : IsFreeDisc D Z p ψ O) :
    range (range ∘ h.stabilised.upper) =
      insert (range (discCircle ψ (1 / 2))) (range (range ∘ D.upper)) :=
  h.isFingerDisc.range_upper

/-- The basepoints of the free stabilisation. -/
theorem range_w (h : IsFreeDisc D Z p ψ O) :
    range h.stabilised.w = insert (ψ 0) (range D.w) :=
  h.isFingerDisc.range_w

/-- A smaller round disc inside a free disc is free. -/
theorem shrink (h : IsFreeDisc D Z p ψ O) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    IsFreeDisc D Z p (fun z => ψ (ε • z)) ((fun z : ℂ => ε • z) ⁻¹' O) := by
  have hsub : ∀ z ∈ closedBall (0 : ℂ) 2, ε • z ∈ closedBall (0 : ℂ) 2 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    nlinarith [norm_nonneg z]
  have hs : ContDiff ℝ ∞ fun z : ℂ => ε • z := contDiff_id.const_smul ε
  refine ⟨h.finite, ⟨h.isDisc.isOpen.preimage hs.continuous,
    h.isDisc.contMDiffOn.comp hs.contMDiff.contMDiffOn fun _ hz => hz,
    h.isDisc.injOn.comp (smul_right_injective ℂ h0.ne').injOn fun _ hz => hz,
    fun z hz => ?_⟩, fun z hz => h.subset (hsub z hz), by simpa using h.centre,
    h.avoids.mono_left ?_⟩
  · refine det_mfderiv_comp_pos (f := fun z : ℂ => ε • z) (g := ψ)
      (hs.contMDiff.mdifferentiableAt (by simp)) (h.isDisc.mdifferentiableAt hz) ?_
      (h.isDisc.det_pos _ hz)
    have hd : fderiv ℝ (fun z : ℂ => ε • z) z = ε • ContinuousLinearMap.id ℝ ℂ :=
      ((hasFDerivAt_id z).const_smul ε).fderiv
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
      (mfderiv_eq_fderiv.trans hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => ε • z) z = _)).symm
    show 0 < (ε • ContinuousLinearMap.id ℝ ℂ).det
    rw [det_eq_im_conj_mul]
    simp [h0]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨ε • z, hsub z hz, rfl⟩

/-- The diagram and the points are carried by a diffeomorphism that fixes what a free disc avoids
and takes one disc to the other. -/
def Carries (D : PointedDiagram) (Z : Set D.Surface) (p : D.Surface) (ψ ψ' : ℂ → D.Surface) :
    Prop :=
  ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
    (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x ∈ obstacles D Z p, e x = x) ∧ ∀ z ∈ closedBall (0 : ℂ) 2, e (ψ z) = ψ' z

/-- A carrying diffeomorphism can be run backwards. -/
theorem Carries.symm (h : Carries D Z p ψ ψ') : Carries D Z p ψ' ψ := by
  obtain ⟨e, he, hfix, hψ⟩ := h
  refine ⟨e.symm, det_mfderiv_symm_pos e he, fun x hx => ?_, fun z hz => ?_⟩
  · conv_lhs => rw [← hfix x hx]
    exact e.symm_apply_apply x
  · rw [← hψ z hz]
    exact e.symm_apply_apply _

/-- Carrying diffeomorphisms compose. -/
theorem Carries.trans {ψ'' : ℂ → D.Surface} (h : Carries D Z p ψ ψ') (h' : Carries D Z p ψ' ψ'') :
    Carries D Z p ψ ψ'' := by
  obtain ⟨e, he, hfix, hψ⟩ := h
  obtain ⟨e', he', hfix', hψ'⟩ := h'
  refine ⟨e.trans e', fun x => ?_, fun x hx => ?_, fun z hz => ?_⟩
  · exact det_mfderiv_comp_pos (f := e) (g := e') (e.contMDiff.mdifferentiable (by simp) x)
      (e'.contMDiff.mdifferentiable (by simp) _) (he x) (he' _)
  · show e' (e x) = x
    rw [hfix x hx, hfix' x hx]
  · show e' (e (ψ z)) = ψ'' z
    rw [hψ z hz, hψ' z hz]

/-- A free disc is carried to its round shrinkings. -/
theorem carries_shrink (h : IsFreeDisc D Z p ψ O) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    Carries D Z p ψ fun z => ψ (ε • z) := by
  obtain ⟨e, he, hfix, heψ⟩ := exists_diffeomorph_shrink h.isDisc
    h.isClosed_obstacles.isOpen_compl zero_le_two h.subset
    (fun _ hx => disjoint_left.1 h.avoids hx) h0 h1
  exact ⟨e, he, fun x hx => hfix x fun hx' => hx' hx, heψ⟩

/-- Discs carried into one another give diffeomorphic stabilisations. -/
theorem areDiffeomorphic_of_carries (h : IsFreeDisc D Z p ψ O) (h' : IsFreeDisc D Z p ψ' O')
    (hc : Carries D Z p ψ ψ') :
    PointedDiagram.AreDiffeomorphic h.stabilised (newPoints ψ Z p) h'.stabilised
      (newPoints ψ' Z p) := by
  obtain ⟨e, he, hfix, hψ⟩ := hc
  exact h.isFingerDisc.areDiffeomorphic_of_fixes h'.isFingerDisc e he hfix hψ

/-- **Independence of the disc.**  Two free discs at one point give diffeomorphic free
stabilisations. -/
theorem areDiffeomorphic (h : IsFreeDisc D Z p ψ O) (h' : IsFreeDisc D Z p ψ' O') :
    PointedDiagram.AreDiffeomorphic h.stabilised (newPoints ψ Z p) h'.stabilised
      (newPoints ψ' Z p) := by
  have hm : ψ' 0 ∈ (obstacles D Z p)ᶜ := h'.notMem (mem_closedBall_self zero_le_two)
  obtain ⟨Ψ, hΨd, hΨfix, hΨ⟩ := exists_diffeomorph_eventuallyEq_disc h.isDisc h'.isDisc
    (h.subset (mem_closedBall_self zero_le_two)) (h'.subset (mem_closedBall_self zero_le_two))
    (h.centre.trans h'.centre.symm) h.isClosed_obstacles.isOpen_compl hm
  obtain ⟨δ, hδ, hδΨ⟩ := Metric.eventually_nhds_iff.1 hΨ
  set ε : ℝ := min 1 (δ / 3)
  have h0 : 0 < ε := lt_min one_pos (by positivity)
  have h1 : ε ≤ 1 := min_le_left _ _
  have hmid : Carries D Z p (fun z => ψ (ε • z)) fun z => ψ' (ε • z) :=
    ⟨Ψ, hΨd, fun x hx => hΨfix x fun hx' => hx' hx, fun z hz => hδΨ (by
      rw [mem_closedBall_zero_iff] at hz
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith [min_le_right (1 : ℝ) (δ / 3), norm_nonneg z])⟩
  exact h.areDiffeomorphic_of_carries h'
    (((h.carries_shrink h0 h1).trans hmid).trans (h'.carries_shrink h0 h1).symm)

end IsFreeDisc

/-- **Free discs exist** in every neighbourhood of a point that is neither on a circle nor a
basepoint. -/
theorem IsFreeDisc.exists_within (D : PointedDiagram) {Z : Set D.Surface} (hZ : Z.Finite)
    {p : D.Surface} (hL : p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
    (hw : p ∉ range D.w) {W : Set D.Surface} (hW : W ∈ 𝓝 p) :
    ∃ ψ O, IsFreeDisc D Z p ψ O ∧ ψ '' closedBall (0 : ℂ) 2 ⊆ W := by
  have hclosed : IsClosed (obstacles D Z p) := by
    refine ((IsClosed.union ?_ ?_).union (finite_range D.w).isClosed).union hZ.sdiff.isClosed
    · exact isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.lower_isSmoothEmbedding i).contMDiff.continuous).isClosed
    · exact isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.upper_isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hp : p ∉ obstacles D Z p := by
    rintro ((h | h) | h)
    · exact hL h
    · exact hw h
    · exact h.2 rfl
  obtain ⟨ψ, O, hψ, hO, h0, hsub⟩ :=
    exists_disc_within p (inter_mem hW (hclosed.isOpen_compl.mem_nhds hp))
  exact ⟨ψ, O, ⟨hZ, hψ, hO, h0, disjoint_left.2 fun _ hx => (hsub hx).2⟩, fun _ hx => (hsub hx).1⟩

end FloerAnalysis.BP
