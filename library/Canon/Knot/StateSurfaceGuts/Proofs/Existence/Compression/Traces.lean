/-
The boundary part in the pieces of a ball split along a bigon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.Split

/-!
# The boundary part in the pieces

In an outer piece two points of `P` have one face exactly when they have one face in the whole
ball.  In the middle the edges of the old disc give one piece each, those of the bigon one.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.connectedComponentIn_fst`.
* `SkeinStructure.Guts.DiscSystem.IsBigonSplit.inter_middle_eq`.
-/

open Set Metric Topology Filter TopManifold
open scoped Real

noncomputable section

namespace SkeinStructure.Guts

/-- Two closed sets with preconnected union and meet: the first is preconnected. -/
theorem isPreconnected_of_union_inter {Y : Type*} [TopologicalSpace Y] {G H : Set Y}
    (hG : IsClosed G) (hH : IsClosed H) (hu : IsPreconnected (G ∪ H))
    (hi : IsPreconnected (G ∩ H)) : IsPreconnected G := by
  rw [isPreconnected_closed_iff]
  intro u v hu' hv' hcov hnu hnv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdis : ∀ x ∈ G, x ∈ u → x ∈ v → False := fun x hx h1 h2 =>
    (hne ▸ (⟨hx, h1, h2⟩ : x ∈ G ∩ (u ∩ v)) : x ∈ (∅ : Set Y))
  have side : ∀ u v : Set Y, IsClosed u → IsClosed v → G ⊆ u ∪ v → (G ∩ u).Nonempty →
      (G ∩ v).Nonempty → (∀ x ∈ G, x ∈ u → x ∈ v → False) → G ∩ H ⊆ u → False := by
    intro u v hu' hv' hcov hnu hnv hdis hsub
    obtain ⟨x, -, hx1, hx2⟩ := isPreconnected_closed_iff.1 hu _ _
      ((hG.inter hu').union hH) (hG.inter hv')
      (fun x hx => by
        rcases hx with hx | hx
        · exact (hcov hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => ⟨hx, h⟩
        · exact Or.inl (Or.inr hx))
      (hnu.imp fun x hx => ⟨Or.inl hx.1, Or.inl hx⟩) (hnv.imp fun x hx => ⟨Or.inl hx.1, hx⟩)
    rcases hx1 with h | h
    · exact hdis x h.1 h.2 hx2.2
    · exact hdis x hx2.1 (hsub ⟨hx2.1, h⟩) hx2.2
  rcases em ((G ∩ H ∩ u).Nonempty) with hmeet | hmeet
  · by_cases hv : (G ∩ H ∩ v).Nonempty
    · obtain ⟨x, hx, h1, h2⟩ := isPreconnected_closed_iff.1 hi u v hu' hv'
        (fun x hx => hcov hx.1) hmeet hv
      exact hdis x hx.1 h1 h2
    · exact side u v hu' hv' hcov hnu hnv hdis fun x hx =>
        (hcov hx.1).resolve_right fun h => hv ⟨x, hx, h⟩
  · exact side v u hv' hu' (union_comm u v ▸ hcov) hnv hnu (fun x hx h1 h2 => hdis x hx h2 h1)
      fun x hx => (hcov hx.1).resolve_left fun h => hmeet ⟨x, hx, h⟩

/-- In a union of finitely many closed sets whose components are relatively open, so are the
components of the union. -/
theorem connectedComponentIn_iUnion_mem_nhdsWithin {Y ι : Type*} [TopologicalSpace Y] [Finite ι]
    {A : ι → Set Y} (hA : ∀ k, IsClosed (A k))
    (h : ∀ k, ∀ x ∈ A k, connectedComponentIn (A k) x ∈ 𝓝[A k] x) {x : Y} :
    connectedComponentIn (⋃ k, A k) x ∈ 𝓝[⋃ k, A k] x := by
  rw [nhdsWithin_iUnion, mem_iSup]
  intro k
  by_cases hx : x ∈ A k
  · exact mem_of_superset (h k x hx) (connectedComponentIn_mono x (subset_iUnion A k))
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 ((hA k).closure_eq.symm ▸ hx)]
    exact mem_bot

/-- The components of a preconnected set are relatively open. -/
theorem connectedComponentIn_mem_nhdsWithin_of_isPreconnected {Y : Type*} [TopologicalSpace Y]
    {A : Set Y} (hA : IsPreconnected A) {x : Y} (hx : x ∈ A) :
    connectedComponentIn A x ∈ 𝓝[A] x :=
  mem_of_superset self_mem_nhdsWithin (hA.subset_connectedComponentIn hx subset_rfl)

/-- A turned curve away from the segment: the arc at a constant speed. -/
theorem turnedCurve_exp {ε : ℝ} {d : ℕ} (hd : 0 < d) (hε : 0 < ε) (hεd : ε * d ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) {u : ℝ} (hu : u ∈ Icc (π / d) (2 * π)) :
    turnedCurve ε d (Complex.exp ((u : ℝ) * Complex.I), s) =
      bandRadius s * Complex.exp (((u / 2 - π / (4 * d) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨hη, hηd, -⟩ := bandAngle_spec hd hε hεd hs
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hπ := Real.pi_pos
  set φ := u / 2 - π / (4 * d) with hφ
  have hlo : π / (4 * d) ≤ φ := by
    have : π / d = 4 * (π / (4 * d)) := by field_simp
    rw [hφ]
    linarith [hu.1]
  have hhi : φ ≤ π - π / (4 * d) := by rw [hφ]; linarith [hu.2]
  have hq : bandAngle ε s < π / (4 * d) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hz : Complex.exp ((u : ℝ) * Complex.I) * bandTurn d =
      Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    rw [bandTurn, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    rw [hφ]
    field_simp
    ring
  rw [turnedCurve, hz]
  set z := Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) with hzdef
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hq4 : π / (4 * d) ≤ π / 4 := by
    apply div_le_div_of_nonneg_left hπ.le (by norm_num)
    linarith
  rcases bandCurve_cases hd hε hεd hz1 hs with ⟨hle, -, -⟩ | ⟨-, -, he, -, -⟩
  · exfalso
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hle
    rw [← arccos_re_eq_abs_arg hz1, Real.cos_arccos (abs_le.1 (hz1 ▸ Complex.abs_re_le_norm z)).1
      (abs_le.1 (hz1 ▸ Complex.abs_re_le_norm z)).2, hzdef, Complex.exp_ofReal_mul_I_re] at hcos
    rcases le_or_gt (2 * φ) π with h | h
    · exact absurd (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) h
        (by linarith : 2 * bandAngle ε s < 2 * φ)) (not_lt.2 hcos)
    · rw [← Real.cos_two_pi_sub (2 * φ)] at hcos
      exact absurd (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith : 2 * π - 2 * φ ≤ π)
        (by linarith : 2 * bandAngle ε s < 2 * π - 2 * φ)) (not_lt.2 hcos)
  · rw [he]
    have hneg : -z = Complex.exp (((2 * φ - π : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, hzdef]
      ring
    have hh : halfAngle z = φ := by
      rw [halfAngle, hneg, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
      ring
    rw [hh]

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ} {τ : ℂ → X}
  {s s' : closedBall (0 : ℂ) 1 × ℝ → X} {M O O' : Set X}

omit [T2Space X] in
/-- A point of `P` in the ball is on the straightened disc. -/
theorem IsBigonDisc.subset_image (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hX : IsPared P) {x : X} (hx : x ∈ P ∩ connectedComponentIn D.cut (D.side i b 0)) :
    ∃ w ∈ closedBall (0 : ℂ) 2, τ w = x := by
  rcases h.sphere_subset ⟨hx.2, Or.inl (hX.subset_boundary hx.1)⟩ with ⟨z, rfl⟩ | hx'
  · have hz := ((D.slab_mem_iff i _).1 hx.1).1
    obtain ⟨v, hv, hvz⟩ := exists_bigonRim_eq (D := D) hne (z := z) hz
    have hn : ‖(2 : ℂ) * v‖ = 2 := by simp [hv]
    refine ⟨2 * v, mem_closedBall_zero_iff.2 hn.le, ?_⟩
    rw [h.collar _ (by rw [hn]; norm_num) hn.le, hn, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp,
      bigonRim_ofReal_mul two_pos, hvz]
    simp [side]
  · exact hx'

/-- A point of a disc pulled towards the origin until its radius is at most `R`. -/
def clampRadius (R : ℝ) (w : ℂ) : ℂ :=
  ((R / max ‖w‖ R : ℝ) : ℂ) * w

omit [T2Space X] in
/-- The pulled point stays in the face of the point. -/
theorem IsBigonDisc.clamp_mem_face (h : IsBigonDisc D i b j j' c ε τ) {R : ℝ} (hR : 1 ≤ R)
    {w : ℂ} (hw : ‖w‖ ≤ 2) (hP : τ w ∈ P) :
    ‖clampRadius R w‖ = min ‖w‖ R ∧ τ (clampRadius R w) ∈ D.face (τ w) := by
  have hR0 : (0 : ℝ) < R := by linarith
  have hcut : ∀ {v : ℂ}, ‖v‖ ≤ 2 → τ v ∈ D.cut := fun hv =>
    connectedComponentIn_subset _ _ (h.mapsTo (mem_closedBall_zero_iff.2 hv)).1
  rcases le_total ‖w‖ R with hle | hle
  · have e : clampRadius R w = w := by simp [clampRadius, max_eq_right hle, hR0.ne']
    rw [e, min_eq_left hle]
    exact ⟨rfl, mem_connectedComponentIn ⟨hP, hcut hw⟩⟩
  · have hw0 : 0 < ‖w‖ := by linarith
    have hn : ∀ a : ℝ, 0 ≤ a → ‖((a / ‖w‖ : ℝ) : ℂ) * w‖ = a := fun a ha => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hw0.ne']
    rw [clampRadius, max_eq_left hle, min_eq_right hle]
    refine ⟨hn R hR0.le, ?_⟩
    have hseg : IsPreconnected ((fun a : ℝ => τ (((a / ‖w‖ : ℝ) : ℂ) * w)) '' Icc R ‖w‖) := by
      refine isPreconnected_Icc.image _ (h.continuousOn.comp (by fun_prop) fun a ha => ?_)
      rw [mem_closedBall_zero_iff, hn a (by linarith [ha.1])]
      linarith [ha.2]
    refine hseg.subset_connectedComponentIn ⟨‖w‖, right_mem_Icc.2 hle, ?_⟩ ?_
      ⟨R, left_mem_Icc.2 hle, rfl⟩
    · simp [div_self hw0.ne']
    · rintro _ ⟨a, ha, rfl⟩
      have ha1 : 1 ≤ a := hR.trans ha.1
      refine ⟨?_, hcut (by rw [hn a (by linarith)]; linarith [ha.2])⟩
      dsimp only
      rw [h.collar _ (by rw [hn a (by linarith)]; exact ha1)
        (by rw [hn a (by linarith)]; linarith [ha.2]), D.slab_mem_iff,
        bigonRim_ofReal_mul (div_pos (by linarith) hw0)]
      rw [h.collar w (hR.trans hle) hw, D.slab_mem_iff] at hP
      exact hP

/-- In the upper outer piece the component of a point of `P` is the part of its face. -/
theorem IsBigonSplit.connectedComponentIn_fst (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') (hX : IsPared P) {x : X} (hx : x ∈ P ∩ O) :
    connectedComponentIn (P ∩ O) x = D.face x ∩ O := by
  set B := connectedComponentIn D.cut (D.side i b 0)
  set T := boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)
  have hOB : O ⊆ B := fun y hy => (hs.split.symm.subset (Or.inl (Or.inr hy))).1
  refine Subset.antisymm (subset_inter ?_ ?_) ?_
  · exact connectedComponentIn_mono _ (inter_subset_inter_right P
      (hOB.trans (connectedComponentIn_subset _ _)))
  · exact (connectedComponentIn_subset _ _).trans inter_subset_right
  set F := D.face x with hF
  have hxc : x ∈ P ∩ D.cut := ⟨hx.1, connectedComponentIn_subset _ _ (hOB hx.2)⟩
  have hFB : F ⊆ P ∩ B := fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1, by
    have hsub := isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxc) ((connectedComponentIn_subset (P ∩ D.cut) x).trans
        inter_subset_right) hy
    rwa [← connectedComponentIn_eq (hOB hx.2)] at hsub⟩
  have hFc : IsClosed F := by
    refine closure_subset_iff_isClosed.1 ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hxc))
      ((hX.isClosed.inter D.isClosed_cut).closure_subset_iff.2 (connectedComponentIn_subset _ _))
  set C := closedBall (0 : ℂ) 2 ∩ τ ⁻¹' F with hC
  have hCc : IsClosed C := h.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall hFc
  have hCimg : τ '' C = F := by
    rw [image_inter_preimage, inter_eq_right]
    exact fun y hy => let ⟨w, hw, e⟩ := h.subset_image hne hX (hFB hy); ⟨w, hw, e⟩
  obtain ⟨w₀, hw₀, hw₀x⟩ : x ∈ τ '' C := hCimg.symm ▸ mem_connectedComponentIn hxc
  have hCp : IsPreconnected C := (isPreconnected_and_mem_closure_of_image
    (isCompact_closedBall 0 2) h.continuousOn h.injOn inter_subset_left hw₀.1
    (hCimg.symm ▸ isPreconnected_connectedComponentIn)
    (subset_closure (mem_image_of_mem τ hw₀))).1
  -- pulled below the radius of the band
  set R := bandRadius (-1 / 4) with hR
  have hR1 : (1 : ℝ) ≤ R := by norm_num [hR, bandRadius]
  have hclamp : ∀ w ∈ C, ‖clampRadius R w‖ = min ‖w‖ R ∧ clampRadius R w ∈ C := by
    rintro w ⟨hw, hwF⟩
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨hn, hf⟩ := h.clamp_mem_face hR1 hw (hFB hwF).1
    refine ⟨hn, mem_closedBall_zero_iff.2 (hn ▸ (min_le_left _ _).trans hw), ?_⟩
    rw [mem_preimage, hF, DiscSystem.face] at hwF ⊢
    rwa [connectedComponentIn_eq hwF]
  set C₁ := C ∩ closedBall 0 R with hC₁
  have hC₁e : clampRadius R '' C = C₁ := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => ⟨(hclamp w hw).2,
      mem_closedBall_zero_iff.2 ((hclamp w hw).1 ▸ min_le_right _ _)⟩) fun w hw => ?_
    refine ⟨w, hw.1, ?_⟩
    simp [clampRadius, max_eq_right (mem_closedBall_zero_iff.1 hw.2), show R ≠ 0 by linarith]
  have hC₁p : IsPreconnected C₁ := by
    rw [← hC₁e]
    refine hCp.image _ (Continuous.continuousOn ?_)
    unfold clampRadius
    exact (Complex.continuous_ofReal.comp (continuous_const.div (continuous_norm.max
      continuous_const) fun w => by linarith [le_max_right ‖w‖ R])).mul continuous_id
  set H := bandHeight ε (-1 / 4) with hH
  have hH0 : 0 < H ∧ H ≤ ε := by
    rw [hH, bandHeight]
    constructor <;> nlinarith [h.pos]
  have hmem : ∀ w ∈ closedBall (0 : ℂ) 2, τ w ∈ O → ‖w‖ ≤ R ∧ H ≤ w.im := by
    intro w hw hwO
    obtain ⟨v, hv, e⟩ : τ w ∈ τ '' outerRegion ε := hs.sphere_fst.subset ⟨hwO, (h.mapsTo hw).2⟩
    rw [← h.injOn (mem_closedBall_zero_iff.2 hv.1) hw e]
    exact (bandLevel_le_iff h.pos).1 hv.2
  set G := C₁ ∩ {w | H ≤ w.im} with hG
  have hGp : IsPreconnected G := by
    by_cases hst : ∃ w ∈ C, |w.im| ≤ ε
    · -- the whole strip is in the face
      have hstrip : ∀ w : ℂ, ‖w‖ ≤ 2 → |w.im| ≤ ε → w ∈ C := by
        obtain ⟨v, hv, hvε⟩ := hst
        intro w hw him
        refine ⟨mem_closedBall_zero_iff.2 hw, ?_⟩
        have h1 : τ v ∈ D.edgeFace i b j := h.strip v (mem_closedBall_zero_iff.1 hv.1) hvε
        have h2 : τ w ∈ D.edgeFace i b j := h.strip w hw him
        rw [mem_preimage, hF, DiscSystem.face, connectedComponentIn_eq hv.2]
        rw [DiscSystem.edgeFace, DiscSystem.face, connectedComponentIn_eq h1] at h2
        exact h2
      refine isPreconnected_of_union_inter (H := C₁ ∩ {w | w.im ≤ H}) ((hCc.inter isClosed_closedBall).inter
        (isClosed_le continuous_const Complex.continuous_im))
        ((hCc.inter isClosed_closedBall).inter
          (isClosed_le Complex.continuous_im (continuous_const (y := H)))) ?_ ?_
      · rw [← inter_union_distrib_left, inter_eq_left.2 fun w _ => le_total H w.im]
        exact hC₁p
      · have : G ∩ (C₁ ∩ {w | w.im ≤ H}) =
            closedBall 0 R ∩ ({w | H ≤ w.im} ∩ {w | w.im ≤ H}) := by
          refine Subset.antisymm (fun w hw => ⟨hw.1.1.2, hw.1.2, hw.2.2⟩) fun w hw => ?_
          have hwC : w ∈ C := by
            refine hstrip w ?_ ?_
            · have := mem_closedBall_zero_iff.1 hw.1
              norm_num [hR, bandRadius] at this
              linarith
            · rw [abs_of_pos (lt_of_lt_of_le hH0.1 hw.2.1)]
              exact le_trans hw.2.2 hH0.2
          exact ⟨⟨⟨hwC, hw.1⟩, hw.2.1⟩, ⟨hwC, hw.1⟩, hw.2.2⟩
        rw [this]
        exact ((convex_closedBall _ _).inter ((convex_halfSpace_ge Complex.imLm.isLinear _).inter
          (convex_halfSpace_le Complex.imLm.isLinear _))).isPreconnected
    · -- the face stays above the strip
      push Not at hst
      have habove : ∀ w ∈ C, ε < w.im := by
        intro w hw
        by_contra hle
        have hpos : ε < w₀.im := by
          have := hmem w₀ hw₀.1 (hw₀x ▸ hx.2)
          have := hst w₀ hw₀
          rwa [abs_of_pos (by linarith)] at this
        obtain ⟨v, hv, hv1⟩ := hCp.intermediate_value hw hw₀ Complex.continuous_im.continuousOn
          (⟨not_lt.1 hle, hpos.le⟩ : ε ∈ Icc w.im w₀.im)
        have := hst v hv
        rw [show v.im = ε from hv1, abs_of_pos h.pos] at this
        exact lt_irrefl _ this
      have : G = C₁ := by
        refine inter_eq_left.2 fun w hw => ?_
        rw [← hC₁e] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        have hv' := habove v hv
        have hv2 := mem_closedBall_zero_iff.1 hv.1
        have hle : R / 2 ≤ R / max ‖v‖ R := div_le_div_of_nonneg_left (by linarith)
          (by linarith [le_max_right ‖v‖ R]) (max_le hv2 (by norm_num [hR, bandRadius]))
        show H ≤ (clampRadius R v).im
        rw [clampRadius, Complex.im_ofReal_mul]
        have h3 := mul_le_mul hle hv'.le h.pos.le (by linarith)
        norm_num [hH, hR, bandRadius, bandHeight] at h3 ⊢
        linarith [h.pos]
      rw [this]
      exact hC₁p
  have hG2 : G ⊆ closedBall (0 : ℂ) 2 := fun w hw => hw.1.1.1
  have hGO : τ '' G ⊆ P ∩ O := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(hFB hw.1.1.2).1, (hs.sphere_fst.symm.subset ⟨w, ⟨mem_closedBall_zero_iff.1 (hG2 hw),
      (bandLevel_le_iff h.pos).2 ⟨mem_closedBall_zero_iff.1 hw.1.2, hw.2⟩⟩, rfl⟩).1⟩
  have hall : ∀ y ∈ F, y ∈ O → y ∈ τ '' G := by
    intro y hy hyO
    obtain ⟨w, hw, rfl⟩ : y ∈ τ '' C := hCimg.symm ▸ hy
    obtain ⟨h1, h2⟩ := hmem w hw.1 hyO
    exact ⟨w, ⟨⟨hw, mem_closedBall_zero_iff.2 h1⟩, h2⟩, rfl⟩
  exact fun y hy => (hGp.image τ (h.continuousOn.mono hG2)).subset_connectedComponentIn
    (hall x (mem_connectedComponentIn hxc) hx.2) hGO (hall y hy.1 hy.2)

/-- The slab pieces of the old edges in the middle. -/
def middleEdgePiece (D : DiscSystem P m) (i : Fin m) (b : Bool) (c : ℝ) (l : Fin (D.sides i)) : Set X :=
  (fun p : closedBall (0 : ℂ) 1 × ℝ => D.slab i (p.1, height b * p.2)) ''
    (D.edgeArc i l ×ˢ Icc 1 (1 + (2 - bandRadius (1 / 4)) * c))

/-- The strip in the middle. -/
def stripPiece (τ : ℂ → X) (ε : ℝ) : Set X :=
  τ '' {w | ‖w‖ ≤ 2 ∧ |w.im| ≤ bandHeight ε (1 / 4)}

/-- The pieces are closed and preconnected. -/
theorem isClosed_isPreconnected_edgePiece (c : ℝ) (l : Fin (D.sides i)) :
    IsClosed (middleEdgePiece D i b c l) ∧ IsPreconnected (middleEdgePiece D i b c l) := by
  have hc : Continuous fun p : closedBall (0 : ℂ) 1 × ℝ => D.slab i (p.1, height b * p.2) :=
    (D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)
  exact ⟨(((isClosed_edgeArc i l).isCompact.prod isCompact_Icc).image hc).isClosed,
    ((isPreconnected_edgeArc i l).prod isPreconnected_Icc).image _ hc.continuousOn⟩

/-- The strip piece is closed and preconnected. -/
theorem IsBigonDisc.isClosed_isPreconnected_stripPiece (h : IsBigonDisc D i b j j' c ε τ) :
    IsClosed (stripPiece τ ε) ∧ IsPreconnected (stripPiece τ ε) := by
  have e : {w : ℂ | ‖w‖ ≤ 2 ∧ |w.im| ≤ bandHeight ε (1 / 4)} = closedBall 0 2 ∩
      ({w | w.im ≤ bandHeight ε (1 / 4)} ∩ {w | -bandHeight ε (1 / 4) ≤ w.im}) := by
    ext w
    simp [abs_le, and_comm]
  have hcl : IsClosed {w : ℂ | ‖w‖ ≤ 2 ∧ |w.im| ≤ bandHeight ε (1 / 4)} :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  have hsub : {w : ℂ | ‖w‖ ≤ 2 ∧ |w.im| ≤ bandHeight ε (1 / 4)} ⊆ closedBall 0 2 :=
    fun w hw => mem_closedBall_zero_iff.2 hw.1
  refine ⟨(((isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hcl hsub).image_of_continuousOn
    (h.continuousOn.mono hsub)).isClosed, ?_⟩
  refine IsPreconnected.image ?_ _ (h.continuousOn.mono hsub)
  rw [e]
  exact ((convex_closedBall 0 2).inter ((convex_halfSpace_le Complex.imLm.isLinear _).inter
    (convex_halfSpace_ge Complex.imLm.isLinear _))).isPreconnected

omit [T2Space X] in
/-- In the collar the strip runs over the edges of the bigon. -/
theorem IsBigonDisc.bigonRim_mem_edgeArc (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') {w : ℂ}
    (h1 : 1 ≤ ‖w‖) (him : |w.im| ≤ bandHeight ε (1 / 4)) :
    bigonRim D j j' w ∈ D.edgeArc i j ∪ D.edgeArc i j' := by
  have hk : (1 : ℝ) ≤ D.sides i := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 j.pos.ne')
  have hε : 2 * ε ≤ 1 := by nlinarith [h.small, h.pos]
  have hh : bandHeight ε (1 / 4) = 7 / 16 * ε := by rw [bandHeight]; ring
  have hre : 7 / 16 ≤ |w.re| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have key : ∀ {a a' : Fin (D.sides i)}, a ≠ a' → ∀ {v : ℂ}, |v.im| ≤ ε * v.re → 0 < v.re →
      bigonRim D a a' v ∈ D.edgeArc i a := by
    intro a a' ha v hv hv0
    rw [← connectedComponentIn_edgePoint]
    set K : Set ℂ := {u | 0 < u.re} ∩ ({u | u.im ≤ ε * u.re} ∩ {u | -(ε * u.re) ≤ u.im})
    have hK : Convex ℝ K := by
      refine (convex_halfSpace_gt Complex.reLm.isLinear _).inter (Convex.inter ?_ ?_)
      · have := convex_halfSpace_le (𝕜 := ℝ) (β := ℝ)
          (f := fun u : ℂ => u.im - ε * u.re)
          ⟨fun x y => by simp; ring, fun r x => by simp; ring⟩ 0
        simpa [sub_nonpos] using this
      · have := convex_halfSpace_ge (𝕜 := ℝ) (β := ℝ)
          (f := fun u : ℂ => u.im + ε * u.re)
          ⟨fun x y => by simp; ring, fun r x => by simp; ring⟩ 0
        convert this using 2
        funext u
        exact propext ⟨fun h => by linarith, fun h => by linarith⟩
    have hK0 : K ⊆ {0}ᶜ := fun u hu h0 => by
      rw [mem_singleton_iff.1 h0] at hu
      exact lt_irrefl 0 (show (0 : ℝ) < 0 by simpa using hu.1)
    refine ((hK.isPreconnected.image _ ((continuousOn_bigonRim ha).mono hK0)
      ).subset_connectedComponentIn ⟨1, ⟨by simp, by simp [h.pos.le], by simp [h.pos.le]⟩,
        bigonRim_one⟩ ?_) ⟨v, ⟨hv0, (abs_le.1 hv).2, (abs_le.1 hv).1⟩, rfl⟩
    rintro _ ⟨u, ⟨hu0, hu1, hu2⟩, rfl⟩
    refine ⟨norm_rimPoint _, ?_⟩
    rw [im_bigonRim_pow]
    have hu : u ≠ 0 := fun e => by simp [e] at hu0
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    set u' := ((‖u‖⁻¹ : ℝ) : ℂ) * u with hu'
    have harg : u'.arg = u.arg := Complex.arg_real_mul _ (inv_pos.2 hn)
    have him' : |u'.im| ≤ ε := by
      rw [hu', Complex.im_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 hn), inv_mul_le_iff₀ hn]
      have := Complex.re_le_norm u
      have h2 : |u.im| ≤ ε * u.re := abs_le.2 ⟨hu2, hu1⟩
      nlinarith [h.pos]
    have hu'1 : 1 ≤ ‖u'‖ := by
      rw [hu', norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
        inv_mul_cancel₀ hn.ne']
    obtain ⟨hsum, -, -⟩ := edgeSteps_add ha
    have hs : (edgeSteps a a' : ℝ) + edgeSteps a' a = D.sides i := by exact_mod_cast hsum
    rw [← harg]
    split_ifs
    · exact cos_nonneg_of_abs_im_le
        (by nlinarith [h.small, h.pos, (edgeSteps a' a).cast_nonneg (α := ℝ)]) hu'1 him'
    · exact cos_nonneg_of_abs_im_le
        (by nlinarith [h.small, h.pos, (edgeSteps a a').cast_nonneg (α := ℝ)]) hu'1 him'
  have hw0 : w ≠ 0 := fun e => by simp [e] at h1; linarith
  rcases lt_or_ge 0 w.re with hpos | hneg
  · rw [abs_of_pos hpos] at hre
    exact Or.inl (key hne (him.trans (by rw [hh]; nlinarith [h.pos])) hpos)
  · rw [abs_of_nonpos hneg] at hre
    refine Or.inr ?_
    have hk' := key hne.symm (v := -w)
      (by simp only [Complex.neg_im, abs_neg, Complex.neg_re]
          exact him.trans (by rw [hh]; nlinarith [h.pos]))
      (by simp only [Complex.neg_re]; linarith)
    rwa [bigonRim_neg hne.symm hw0] at hk'

omit [T2Space X] in
/-- A point of the collar is the point of a radius on the straightened disc. -/
theorem IsBigonDisc.exists_collar_eq (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) {t : ℝ} (ht : t ∈ Icc 1 (1 + c)) :
    ∃ w : ℂ, ‖w‖ = 2 - (t - 1) / c ∧ bigonRim D j j' w = z ∧
      τ w = D.slab i (z, height b * t) := by
  obtain ⟨v, hv, hvz⟩ := exists_bigonRim_eq (D := D) hne (z := z) hz
  have hc := h.pos_c
  set a := 2 - (t - 1) / c with ha
  have h0 : 0 ≤ (t - 1) / c := div_nonneg (by linarith [ht.1]) hc.le
  have h1 : (t - 1) / c ≤ 1 := by rw [div_le_one hc]; linarith [ht.2]
  have hn : ‖(a : ℂ) * v‖ = a := by
    rw [norm_mul, hv, Complex.norm_real, Real.norm_of_nonneg (by rw [ha]; linarith), mul_one]
  have hr : bigonRim D j j' ((a : ℂ) * v) = z := by
    rw [bigonRim_ofReal_mul (by rw [ha]; linarith), hvz]
  refine ⟨(a : ℂ) * v, hn, hr, ?_⟩
  rw [h.collar _ (by rw [hn, ha]; linarith) (by rw [hn, ha]; linarith), hn, hr]
  congr 2
  rw [ha]
  field_simp
  ring

omit [T2Space X] in
/-- The part of `P` in the middle: the slab pieces of the edges and the strip. -/
theorem IsBigonSplit.inter_middle_eq (hs : IsBigonSplit D i b j j' ε τ s s' M O O')
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j') (hX : IsPared P) :
    P ∩ M = (⋃ l, middleEdgePiece D i b c l) ∪ stripPiece τ ε := by
  set R := bandRadius (1 / 4) with hR
  have hR' : R = 25 / 16 := by rw [hR, bandRadius]; norm_num
  have hbb : height b * height b = 1 := by cases b <;> simp [height]
  refine Subset.antisymm ?_ (union_subset (iUnion_subset fun l => ?_) ?_)
  · rintro x ⟨hxP, hxM⟩
    rcases hs.sphere_middle.subset ⟨hxM, Or.inl (hX.subset_boundary hxP)⟩ with
      ⟨z, rfl⟩ | ⟨w, ⟨hw, hw1, hw2⟩, rfl⟩
    · obtain ⟨l, hl⟩ := exists_mem_edgeArc (D := D) ((D.slab_mem_iff i _).1 hxP) j.pos.ne'
      refine Or.inl (mem_iUnion.2 ⟨l, (z, 1), ⟨hl, le_rfl, ?_⟩, by simp [side]⟩)
      rw [← hR, hR']
      nlinarith [h.pos_c]
    · by_cases hn : R ≤ ‖w‖
      · have e := h.collar w (by linarith) hw
        rw [e, D.slab_mem_iff] at hxP
        obtain ⟨l, hl⟩ := exists_mem_edgeArc (D := D) (z := bigonRim D j j' w) hxP j.pos.ne'
        refine Or.inl (mem_iUnion.2 ⟨l, (_, 1 + (2 - ‖w‖) * c), ⟨hl, ?_, ?_⟩, e.symm⟩)
        · nlinarith [h.pos_c]
        · rw [← hR]
          nlinarith [h.pos_c]
      · refine Or.inr ⟨w, ⟨hw, abs_le.2 ⟨?_, ?_⟩⟩, rfl⟩
        · have := ((le_bandLevel_iff h.pos).1 hw2).resolve_left (by rwa [norm_neg])
          simp only [Complex.neg_im] at this
          linarith
        · exact ((le_bandLevel_iff h.pos).1 hw1).resolve_left hn
  · rintro _ ⟨⟨z, t⟩, ⟨hz, ht1, ht2⟩, rfl⟩
    have hze := edgeArc_subset_edges i l hz
    have hc := h.pos_c
    obtain ⟨w, hn, -, e⟩ := h.exists_collar_eq hne hze.1 (t := t)
      ⟨ht1, by rw [← hR, hR'] at ht2; nlinarith⟩
    have hwR : R ≤ ‖w‖ := by
      have : (t - 1) / c ≤ 2 - R := by rw [div_le_iff₀ hc, hR]; linarith
      linarith
    have hw2 : ‖w‖ ≤ 2 := by
      have : 0 ≤ (t - 1) / c := div_nonneg (by linarith) hc.le
      linarith
    refine ⟨(D.slab_mem_iff i _).2 hze, ?_⟩
    show D.slab i (z, height b * t) ∈ M
    rw [← e]
    exact (hs.sphere_middle.symm.subset (Or.inr ⟨w, ⟨hw2,
      (le_bandLevel_iff h.pos).2 (Or.inl hwR),
      (le_bandLevel_iff h.pos).2 (Or.inl (by rwa [norm_neg]))⟩, rfl⟩)).1
  · rintro _ ⟨w, ⟨hw, him⟩, rfl⟩
    have hh : bandHeight ε (1 / 4) = 7 / 16 * ε := by rw [bandHeight]; ring
    refine ⟨(connectedComponentIn_subset _ _ (h.strip w hw (him.trans ?_))).1,
      (hs.sphere_middle.symm.subset (Or.inr ⟨w, ⟨hw, (le_bandLevel_iff h.pos).2
        (Or.inr (abs_le.1 him).2), (le_bandLevel_iff h.pos).2
        (Or.inr (by simp only [Complex.neg_im]; linarith [(abs_le.1 him).1]))⟩, rfl⟩)).1⟩
    rw [hh]
    linarith [h.pos]

end DiscSystem

end SkeinStructure.Guts

end
