/-
The windows of the closed strands of a picture, and the direction of discs.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Unique.PictureNetwork
import Canon.Lemmas.LowDimensionalTopology.Topology.DiscIsotopy
import Canon.Lemmas.Manifold.WindowsAlike

/-!
# Windows on the closed strands of a picture

A picture that shows a planar arc diagram has windows on its closed strands. One may reflect them, so
that the windows of two pictures of one diagram turn the same way and have the same regions above
and below the strand.

## Main results

* `RefinedNotions.ArcPicture.Shows.exists_isWindowed`
* `RefinedNotions.IsWindowed.exists_sameTurn`
* `RefinedNotions.sameTurn_discs`: the holes of two pictures turn the same way.
-/

open Set Metric Jordan BarNatan FurtherNotions Underlying
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {d k : ℕ} {ks : Fin d → ℕ} {p : Fin k → ℂ} {P P' : ArcPicture ks p}
  {D : PlanarArcCode (Fin d) ks k}

/-- A closed strand stays away from the rims. -/
theorem ArcPicture.away_of_closed {K : Set ℂ}
    (hK : K ∈ connectedComponentIn P.strands '' P.strands) (hx : ∀ x, P.point x ∉ K) {z : ℂ}
    (hz : z ∈ K) : ‖z‖ < 1 ∧ ∀ i, 3 < ‖P.coord i z‖ := by
  obtain ⟨y, -, rfl⟩ := hK
  have hzS := connectedComponentIn_subset _ _ hz
  refine ⟨(mem_closedBall_zero_iff.1 (P.strands_subset hzS)).lt_of_ne fun h1 => ?_, fun i => ?_⟩
  · obtain ⟨j, rfl⟩ := P.strands_inter_sphere.subset ⟨hzS, mem_sphere_zero_iff_norm.2 h1⟩
    exact hx (Sum.inl j) hz
  · by_contra h1
    rw [not_lt] at h1
    obtain ⟨w, rfl⟩ : ∃ w, P.hole i w = z := ⟨_, P.hole_coord i z⟩
    rw [P.coord_hole] at h1
    obtain ⟨j, t, ht, rfl⟩ := (P.hole_mem_strands_iff i h1).1 hzS
    rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      at h1
    -- the ray from the marked point
    have h2 : IsPreconnected ((fun s : ℝ => P.hole i (s * markedPoint (ks i) j)) '' Icc 2 t) :=
      isPreconnected_Icc.image _ ((P.contDiff_hole i).continuous.comp (by fun_prop)).continuousOn
    have h3 : (fun s : ℝ => P.hole i (s * markedPoint (ks i) j)) '' Icc 2 t ⊆ P.strands := by
      rintro _ ⟨s, hs, rfl⟩
      refine (P.hole_mem_strands_iff i ?_).2 ⟨j, s, hs.1, rfl⟩
      rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hs.1])]
      exact hs.2.trans h1
    refine hx (Sum.inr ⟨i, j⟩) ?_
    rw [connectedComponentIn_eq hz]
    exact h2.subset_connectedComponentIn (mem_image_of_mem _ (right_mem_Icc.2 ht)) h3
      ⟨2, left_mem_Icc.2 ht, by simp [point]⟩

/-- **A picture has windows on its closed strands.** -/
theorem ArcPicture.Shows.exists_isWindowed (hP : P.Shows D) :
    ∃ (C : Fin D.regions → Set ℂ) (L : Fin D.toArcDiagram.loops → Set ℂ)
      (v : Fin D.toArcDiagram.loops → ℂ ≃ₜ ℂ) (r : Fin D.toArcDiagram.loops → Bool → Fin D.regions),
      IsWindowed P D.toArcDiagram C L v r ∧ (∀ l, D.sides l = s(r l true, r l false)) ∧
      (∀ x, ∀ᶠ ε in 𝓝[>] 0, P.nextTo ε x ∈ C (D.region x)) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, -Complex.exp (ε * Complex.I) ∈ C (D.base none)) ∧
      ∀ i, P.hole i (-2) ∈ C (D.base (some i)) := by
  obtain ⟨hPD, C, L, hC, hCr, hL, hLr, h1, h2, h3, h4⟩ := hP
  have hLm := fun l => hLr.subset (mem_range_self l)
  have haway : ∀ l, ∀ z ∈ L l, ‖z‖ < 1 ∧ ∀ i, 3 < ‖P.coord i z‖ := fun l z =>
    away_of_closed (hLm l).1 (hLm l).2
  have hLc : ∀ l, IsCompact (L l) := fun l => P.isCompact_strands.of_isClosed_subset
    (isClosed_of_mem_pieces P.isClosed_strands (hLm l).1) (subset_of_mem_pieces (hLm l).1)
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun l => 𝓝ˢ (L l))
    fun l m hlm => (SeparatedNhds.of_isCompact_isCompact (hLc l) (hLc m)
      (disjoint_left.2 fun z hz hz' => hlm (hL
        (eq_of_mem_pieces (hLm l).1 (hLm m).1 hz hz')))).disjoint_nhdsSet
  have hO' : IsOpen {z : ℂ | ‖z‖ < 1 ∧ ∀ i, 3 < ‖P.coord i z‖} := by
    have : {z : ℂ | ‖z‖ < 1 ∧ ∀ i, 3 < ‖P.coord i z‖} =
        {z | ‖z‖ < 1} ∩ ⋂ i, {z | 3 < ‖P.coord i z‖} := by
      ext z
      simp
    rw [this]
    exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (P.contDiff_coord i).continuous.norm)
  choose v a b hab hv hw using fun l => P.exists_loopWindow hC hCr (hLm l).1 (hLm l).2
    (isOpen_interior.inter hO') (subset_inter (subset_interior_iff_mem_nhdsSet.2 (hO l)) (haway l))
  refine ⟨C, L, v, fun l c => if c then a l else b l, ⟨hPD, hCr, hL, hLr, fun l w hw' =>
    (hw l w hw').1.2, fun l m hlm => (hOd hlm).mono ?_ ?_, fun l w hw' => (hw l w hw').2.1,
    fun l w hw' => (hw l w hw').2.2.1, fun l w hw' => (hw l w hw').2.2.2⟩, fun l => ?_, h1, h2, h3⟩
  · rintro _ ⟨w, hw', rfl⟩
    exact interior_subset (hw l w (mem_closedBall_zero_iff.1 hw')).1.1
  · rintro _ ⟨w, hw', rfl⟩
    exact interior_subset (hw m w (mem_closedBall_zero_iff.1 hw')).1.1
  · refine Sym2.ext fun c => ?_
    rw [h4, hv]
    simp

/-- The half turn of the unit disc is the restriction of a homeomorphism with compact support. -/
theorem exists_halfTurn : ∃ g : ℂ ≃ₜ ℂ, (∀ z, 2 ≤ ‖z‖ → g z = z) ∧ ∀ z, ‖z‖ ≤ 1 → g z = -z := by
  set f : ℝ → ℂ → ℂ := fun s z =>
    z * Complex.exp ((s * max 0 (min 1 (2 - ‖z‖)) * Real.pi : ℝ) * Complex.I) with hf
  have hn : ∀ s z, ‖f s z‖ = ‖z‖ := fun s z => by
    rw [hf]
    dsimp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hi : ∀ s z, f (-s) (f s z) = z := fun s z => by
    have h1 : f (-s) (f s z) = f s z *
        Complex.exp ((-s * max 0 (min 1 (2 - ‖f s z‖)) * Real.pi : ℝ) * Complex.I) := rfl
    rw [h1, hn, hf]
    dsimp only
    rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    simp
  refine ⟨⟨⟨f 1, f (-1), fun z => hi 1 z, fun z => by simpa using hi (-1) z⟩, by
    simp only [hf]; fun_prop, by simp only [hf]; fun_prop⟩, fun z hz => ?_, fun z hz => ?_⟩
  · show f 1 z = z
    simp [hf, max_eq_left ((min_le_right 1 (2 - ‖z‖)).trans (sub_nonpos.2 hz))]
  · show f 1 z = -z
    simp [hf, min_eq_left (show 1 ≤ 2 - ‖z‖ by linarith)]

theorem SameTurn.trans {h h' h'' : ℂ ≃ₜ ℂ} (h₁ : SameTurn h h') (h₂ : SameTurn h' h'') :
    SameTurn h h'' := by
  obtain ⟨g, R, hg, hgh⟩ := h₁
  obtain ⟨g', R', hg', hgh'⟩ := h₂
  refine ⟨g.trans g', max R R', fun z hz => ?_, fun w hw => ?_⟩
  · show g' (g z) = z
    rw [hg z ((le_max_left _ _).trans hz), hg' z ((le_max_right _ _).trans hz)]
  · show g' (g (h w)) = h'' w
    rw [hgh w hw, hgh' w hw]

/-- A disc may be turned by half a turn. -/
theorem sameTurn_neg (h : ℂ ≃ₜ ℂ) : SameTurn h ((Homeomorph.neg ℂ).trans h) := by
  obtain ⟨g, hg, hg'⟩ := exists_halfTurn
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) 2).image h.continuous).isBounded.subset_ball 0
  refine ⟨h.symm.trans (g.trans h), R, fun z hz => ?_, fun w hw => ?_⟩
  · show h (g (h.symm z)) = z
    rw [hg, h.apply_symm_apply]
    by_contra h1
    have h2 := hR ⟨h.symm z, mem_closedBall_zero_iff.2 (not_le.1 h1).le, h.apply_symm_apply z⟩
    exact (mem_ball_zero_iff.1 h2).not_ge hz
  · show h (g (h.symm (h w))) = h (-w)
    rw [h.symm_apply_apply, hg' w hw]

/-- **Two discs turn the same way** after one of them has been reflected, if need be. One may choose
whether the half planes of the disc are kept or exchanged. -/
theorem exists_sameTurn (h h' : ℂ ≃ₜ ℂ) (c : Bool) : ∃ f : ℂ ≃ₜ ℂ, (∀ w, ‖f w‖ = ‖w‖) ∧
    (∀ w, (f w).im = if c then w.im else -w.im) ∧ SameTurn h (f.trans h') := by
  obtain ⟨H, r, ⟨F, K, hK, -, -, -, rfl, hFK⟩, hr, hH⟩ := LowDimensionalTopology.exists_isMovedWithin_disc
    isOpen_univ isPreconnected_univ (fun x _ => ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph
      |>.toOpenPartialHomeomorph, mem_univ x⟩) h.isOpenEmbedding h'.isOpenEmbedding
    (subset_univ _) (subset_univ _)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have hF : ∀ z, R ≤ ‖z‖ → F 1 z = z := fun z hz => hFK 1 z fun h1 =>
    (mem_ball_zero_iff.1 (hR h1)).not_ge hz
  rcases hr with rfl | rfl
  · have h1 : SameTurn h h' := ⟨F 1, R, hF, hH⟩
    cases c
    · exact ⟨Homeomorph.neg ℂ, norm_neg, Complex.neg_im, h1.trans (sameTurn_neg h')⟩
    · exact ⟨Homeomorph.refl ℂ, fun _ => rfl, fun _ => rfl, h1⟩
  · have h1 : SameTurn h (Complex.conjCLE.toHomeomorph.trans h') := ⟨F 1, R, hF, hH⟩
    cases c
    · exact ⟨Complex.conjCLE.toHomeomorph, Complex.norm_conj, Complex.conj_im, h1⟩
    · exact ⟨(Homeomorph.neg ℂ).trans Complex.conjCLE.toHomeomorph,
        fun w => (Complex.norm_conj (-w)).trans (norm_neg w),
        fun w => (Complex.conj_im (-w)).trans (by simp), h1.trans (sameTurn_neg _)⟩

/-- Positively parametrised round discs turn the same way. -/
theorem sameTurn_discs {Λ Λ' : Type*} (v : Λ → ℂ ≃ₜ ℂ) (v' : Λ' → ℂ ≃ₜ ℂ) (i : Fin d) :
    SameTurn (P.discs v (Sum.inl i)) (P'.discs v' (Sum.inl i)) := by
  set f : ArcPicture ks p → ℂ → ℂ := fun Q w => Q.center i + Q.axis i * 2 * w
  have h2 : ∀ Q : ArcPicture ks p, Q.axis i * 2 ≠ 0 := fun Q =>
    mul_ne_zero (Q.axis_ne_zero i) two_ne_zero
  have hf : ∀ Q w, HasFDerivAt (f Q) (ContinuousLinearMap.mul ℝ ℂ (Q.axis i * 2)) w := fun Q w =>
    (ContinuousLinearMap.mul ℝ ℂ (Q.axis i * 2)).hasFDerivAt.const_add _
  have hc : ∀ Q, ContDiff ℝ ∞ (f Q) := fun Q => by fun_prop
  have hi : ∀ Q, (f Q).Injective := fun Q w w' h => mul_left_cancel₀ (h2 Q) (add_left_cancel h)
  have hb : ∀ Q w, Function.Bijective (fderiv ℝ (f Q) w) := fun Q w => by
    rw [(hf Q w).fderiv]
    exact (Equiv.mulLeft₀ _ (h2 Q)).bijective
  have hdet : ∀ Q, 0 < (fderiv ℝ (f Q) 0).det := fun Q => by
    rw [(hf Q 0).fderiv]
    show 0 < Algebra.norm ℝ (Q.axis i * 2)
    rw [Algebra.norm_complex_apply, Complex.normSq_pos]
    exact h2 Q
  obtain ⟨Θ, ⟨hΘ, -, ⟨Θ', hΘ', hinv⟩, K, hK, -, hid⟩, h⟩ :=
    Manifold.exists_isSupportedFamily_eqOn_closedBall isOpen_univ isPreconnected_univ (hc P) (hi P)
      (hb P) (subset_univ _) (hc P') (hi P') (hb P') (subset_univ _) (mul_pos (hdet P) (hdet P')) 1
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  exact ⟨⟨⟨Θ 1, Θ' 1, fun z => (hinv 1 z).1, fun z => (hinv 1 z).2⟩,
    (hΘ.comp (contDiff_const.prodMk contDiff_id)).continuous,
    (hΘ'.comp (contDiff_const.prodMk contDiff_id)).continuous⟩, R,
    fun z hz => hid 1 z fun h1 => (mem_ball_zero_iff.1 (hR h1)).not_ge hz,
    fun w hw => h w (mem_closedBall_zero_iff.2 hw)⟩

/-- The windows of a picture may be reflected. -/
theorem IsWindowed.exists_sameTurn {D : ArcDiagram (Fin d) ks k} {n : ℕ} {C : Fin n → Set ℂ}
    {L : Fin D.loops → Set ℂ} {v v' : Fin D.loops → ℂ ≃ₜ ℂ} {r r' : Fin D.loops → Bool → Fin n}
    (h : IsWindowed P D C L v r)
    (hr : ∀ l, (s(r l true, r l false) : Sym2 (Fin n)) = s(r' l true, r' l false)) :
    ∃ v'', IsWindowed P D C L v'' r' ∧ ∀ l, SameTurn (v' l) (v'' l) := by
  have key : ∀ l, ∃ f : ℂ ≃ₜ ℂ, (∀ w, ‖f w‖ = ‖w‖) ∧ SameTurn (v' l) (f.trans (v l)) ∧
      ((∀ w, (f w).im = w.im) ∧ r l = r' l ∨ (∀ w, (f w).im = -w.im) ∧ r l = r' l ∘ not) := by
    intro l
    rcases Sym2.eq_iff.1 (hr l) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨f, hf, hf', ht⟩ := RefinedNotions.exists_sameTurn (v' l) (v l) true
      exact ⟨f, hf, ht, Or.inl ⟨hf', by ext c; cases c <;> simp [h1, h2]⟩⟩
    · obtain ⟨f, hf, hf', ht⟩ := RefinedNotions.exists_sameTurn (v' l) (v l) false
      exact ⟨f, hf, ht, Or.inr ⟨hf', by ext c; cases c <;> simp [h1, h2]⟩⟩
  choose f hf ht hfr using key
  have him : ∀ l, f l '' closedBall 0 2 = closedBall 0 2 := fun l => by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [mem_closedBall_zero_iff, hf, ← mem_closedBall_zero_iff]
    · intro hz
      refine ⟨(f l).symm z, ?_, (f l).apply_symm_apply z⟩
      rwa [mem_closedBall_zero_iff, ← hf l, (f l).apply_symm_apply, ← mem_closedBall_zero_iff]
  refine ⟨fun l => (f l).trans (v l), ⟨h.isPictureOf, h.range_region, h.injective, h.range_loop,
    fun l w hw => h.mem_ball l _ ((hf l w).trans_le hw), fun l m hlm => ?_, fun l w hw => ?_,
    fun l w hw hw' => ?_, fun l w hw hw' => ?_⟩, ht⟩
  · show Disjoint ((v l ∘ f l) '' _) ((v m ∘ f m) '' _)
    rw [image_comp, image_comp, him, him]
    exact h.disjoint hlm
  · refine (h.mem_loop_iff l _ ((hf l w).trans_le hw)).trans ?_
    rcases hfr l with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
  · rcases hfr l with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ▸ h.mem_above l _ ((hf l w).trans_le hw) (lt_of_lt_of_eq hw' (h1 w).symm)
    · have := h.mem_below l _ ((hf l w).trans_le hw) (by rw [h1]; linarith)
      rwa [h2] at this
  · rcases hfr l with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ▸ h.mem_below l _ ((hf l w).trans_le hw) ((h1 w).trans_lt hw')
    · have := h.mem_above l _ ((hf l w).trans_le hw) (by rw [h1]; linarith)
      rwa [h2] at this

end RefinedNotions
