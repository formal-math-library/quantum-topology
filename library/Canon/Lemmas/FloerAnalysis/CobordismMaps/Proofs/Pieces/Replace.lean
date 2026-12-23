/-
The function of one part of a cut piece is replaced.
-/
import Canon.Lemmas.Bordism.MorseValues
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Assoc
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.EndBlend
import Canon.Lemmas.Manifold.FiberwiseCritical

/-!
# The function of a part is replaced

A height of one part of a cut piece which agrees with the old one near the seam glues to a height
of the piece.  Any height of the part becomes one which does, by a change of the value and a blend
near the seam without new critical points; if it cuts the part, only the piece next to the seam
changes, by homotopies in every class of its indices.

## Main results

* `FloerAnalysis.Piece.HasIndices.blend`, `areHomotopicIn_blend`: blends;
* `FloerAnalysis.Piece.IsCutVia.exists_glue_left`, `exists_glue_right`: gluing;
* `FloerAnalysis.Piece.IsCutVia.exists_replace_left`, `exists_replace_right`: replacement.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace FloerAnalysis.Piece

variable {X X' Y Z : BasedThreeManifold}

/-- A blend with a second function which adds no critical point where the cutoff is supported and
respects the two ends is a height with the same indices. -/
theorem HasIndices.blend {P : Piece X X'} {s : Set ℕ} (h : P.HasIndices s)
    {cut f : P.cob.bordism.carrier → ℝ} (hcs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ cut)
    (hfs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f) (hc : ∀ x, cut x ∈ Icc (0 : ℝ) 1)
    (hval : ∀ x, cut x ≠ 0 →
      f x ∈ Icc (0 : ℝ) 1 ∧ (f x = 0 ↔ P.fn x = 0) ∧ (f x = 1 ↔ P.fn x = 1))
    (hno : ∀ x ∈ tsupport cut,
      ¬ IsCriticalPoint (𝓡∂ 4) (fun z => (1 - cut z) * P.fn z + cut z * f z) x) :
    HasIndices ⟨P.cob, fun z => (1 - cut z) * P.fn z + cut z * f z⟩ s := by
  have hev : ∀ x, x ∉ tsupport cut →
      (fun z => (1 - cut z) * P.fn z + cut z * f z) =ᶠ[𝓝 x] P.fn := fun x hx =>
    (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun z hz => by simp [hz]
  have hnot : ∀ x, IsCriticalPoint (𝓡∂ 4) (fun z => (1 - cut z) * P.fn z + cut z * f z) x →
      x ∉ tsupport cut ∧ IsCriticalPoint (𝓡∂ 4) P.fn x := fun x hx =>
    have hx' : x ∉ tsupport cut := fun hm => hno x hm hx
    ⟨hx', (isCriticalPoint_congr_of_eventuallyEq (hev x hx')).1 hx⟩
  have hends : ∀ c : ℝ, (∀ x, cut x ≠ 0 → (f x = c ↔ P.fn x = c)) → (c = 0 ∨ c = 1) → ∀ x,
      (1 - cut x) * P.fn x + cut x * f x = c ↔ P.fn x = c := by
    intro c hiff hc01 x
    by_cases h0 : cut x = 0
    · simp [h0]
    obtain ⟨hf, hi⟩ := And.intro (hval x h0).1 (hiff x h0)
    obtain ⟨hb0, hb1⟩ := hc x
    obtain ⟨hp0, hp1⟩ := h.1.mem_Icc x
    refine ⟨fun e => hi.1 ?_, fun e => by rw [hi.2 e, e]; ring⟩
    have hpos : 0 < cut x := hb0.lt_of_ne' h0
    rcases hc01 with rfl | rfl
    · nlinarith [hf.1, mul_nonneg (sub_nonneg.2 hb1) hp0, mul_nonneg hpos.le hf.1]
    · nlinarith [hf.2, mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hp1),
        mul_nonneg hpos.le (sub_nonneg.2 hf.2)]
  refine ⟨{
    contMDiff := ((contMDiff_const.sub hcs).mul h.1.contMDiff).add (hcs.mul hfs)
    mem_Icc := fun x => ?_
    eq_zero_iff := fun x => (hends 0 (fun y hy => (hval y hy).2.1) (.inl rfl) x).trans
      (h.1.eq_zero_iff x)
    eq_one_iff := fun x => (hends 1 (fun y hy => (hval y hy).2.2) (.inr rfl) x).trans
      (h.1.eq_one_iff x)
    isInteriorPoint := fun x hx => h.1.isInteriorPoint x (hnot x hx).2
    nondegenerate := fun x hx => (isNondegenerateCriticalPoint_congr_of_eventuallyEq
      (hev x (hnot x hx).1)).2 (h.1.nondegenerate x (hnot x hx).2) }, fun x hx => ?_⟩
  · show (1 - cut x) * P.fn x + cut x * f x ∈ Icc (0 : ℝ) 1
    by_cases h0 : cut x = 0
    · simpa [h0] using h.1.mem_Icc x
    exact convex_Icc (0 : ℝ) 1 (h.1.mem_Icc x) (hval x h0).1 (sub_nonneg.2 (hc x).2) (hc x).1
      (by ring)
  · show morseIndexB (𝓡∂ 4) (fun z => (1 - cut z) * P.fn z + cut z * f z) x ∈ s
    rw [morseIndex_congr_add_const (c := 0) ((hev x (hnot x hx).1).mono fun y hy =>
      hy.trans (add_zero _).symm)]
    exact h.2 x (hnot x hx).2

/-- A change of the value followed by a blend as in `HasIndices.blend`, made gradually, is a
homotopy in every class of the indices. -/
theorem areHomotopicIn_blend {P : Piece X X'} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hd : ∀ t, 0 < deriv θ t) (h0 : θ 0 = 0) (h1 : θ 1 = 1) {κ e : P.cob.bordism.carrier → ℝ}
    (hκs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ κ) (hes : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ e)
    (hκ : ∀ x, κ x ∈ Icc (0 : ℝ) 1)
    (hval : ∀ x, κ x ≠ 0 →
      e x ∈ Icc (0 : ℝ) 1 ∧ (e x = 0 ↔ P.fn x = 0) ∧ (e x = 1 ↔ P.fn x = 1))
    (hno : ∀ b ∈ Icc (0 : ℝ) 1, ∀ x ∈ tsupport κ,
      ¬ IsCriticalPoint (𝓡∂ 4) (fun z => (1 - b * κ z) * θ (P.fn z) + b * κ z * e z) x)
    {s : Set ℕ} (h : P.HasIndices s) :
    AreHomotopicIn P.cob s P.fn fun z => (1 - κ z) * θ (P.fn z) + κ z * e z := by
  have hm : StrictMono θ := strictMono_of_deriv_pos hd
  let a : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  let b : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1)
  let F : ℝ → P.cob.bordism.carrier → ℝ := fun t z =>
    (1 - b t * κ z) * ((1 - a t) * P.fn z + a t * θ (P.fn z)) + b t * κ z * e z
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨F, ?_, ?_, ?_, fun t _ => ?_⟩
  · have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × P.cob.bordism.carrier => a q.1 := ha.contMDiff.comp contMDiff_fst
    have hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × P.cob.bordism.carrier => b q.1 * κ q.2 :=
      (hb.contMDiff.comp contMDiff_fst).mul (hκs.comp contMDiff_snd)
    have hP := h.1.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    exact ((contMDiff_const.sub hB).mul (((contMDiff_const.sub hA).mul hP).add
      (hA.mul (hθ.contMDiff.comp hP)))).add (hB.mul (hes.comp contMDiff_snd))
  · funext z
    simp [F, a, b, Real.smoothTransition.zero_of_nonpos]
  · funext z
    simp [F, a, b, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num),
      Real.smoothTransition.one_of_one_le one_le_two]
  · have hat : a t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hbt : b t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hψ : ContDiff ℝ ∞ fun y : ℝ => (1 - a t) * y + a t * θ y :=
      (contDiff_const.mul contDiff_id).add (contDiff_const.mul hθ)
    have hψd : ∀ y, 0 < deriv (fun y : ℝ => (1 - a t) * y + a t * θ y) y := fun y => by
      have hdz : HasDerivAt (fun y : ℝ => (1 - a t) * y + a t * θ y)
          ((1 - a t) * 1 + a t * deriv θ y) y :=
        ((hasDerivAt_id y).const_mul (1 - a t)).add
          (((hθ.differentiable (by simp) y).hasDerivAt).const_mul (a t))
      rw [hdz.deriv]
      rcases hat.2.eq_or_lt with e' | hlt
      · simpa [e'] using hd y
      · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hat.1 (hd y).le)
    have hbase := h.reparam (φ := fun y => (1 - a t) * y + a t * θ y) hψ hψd (by simp [h0])
      (by simp [h1])
    by_cases hb0 : b t = 0
    · have hF : F t = fun z => (1 - a t) * P.fn z + a t * θ (P.fn z) := funext fun z => by
        simp [F, hb0]
      rw [hF]
      exact hbase
    have ha1 : a t = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      by_contra hlt
      exact hb0 (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hlt]))
    have hF : F t = fun z => (1 - b t * κ z) * θ (P.fn z) + b t * κ z * e z := funext fun z => by
      simp [F, ha1]
    rw [hF]
    refine (h.reparam hθ hd h0 h1).blend (contMDiff_const.mul hκs) hes
      (fun x => ⟨mul_nonneg hbt.1 (hκ x).1, mul_le_one₀ hbt.2 (hκ x).1 (hκ x).2⟩)
      (fun x hx => ?_) fun x hx => hno _ hbt x (tsupport_mul_subset_right hx)
    obtain ⟨he, he0, he1⟩ := hval x (right_ne_zero_of_mul hx)
    exact ⟨he, he0.trans ⟨fun e' => by simp [e', h0], fun e' => hm.injective (e'.trans h0.symm)⟩,
      he1.trans ⟨fun e' => by simp [e', h1], fun e' => hm.injective (e'.trans h1.symm)⟩⟩

namespace IsSideVia

variable {P : Piece X X'} {Q : Piece Y Z} {j : Q.cob.bordism.carrier → P.cob.bordism.carrier}
  {S : Set P.cob.bordism.carrier} (h : P.IsSideVia Q j S)
include h

/-- A function which is not critical in the piece is not critical on the side. -/
theorem not_isCriticalPoint_affine {F : P.cob.bordism.carrier → ℝ}
    (hF : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ F) {G : Q.cob.bordism.carrier → ℝ} {α β : ℝ} (hβ : β ≠ 0)
    (hG : ∀ z, G z = α + β * F (j z)) {x : Q.cob.bordism.carrier}
    (hx : ¬ IsCriticalPoint (𝓡∂ 4) F (j x)) : ¬ IsCriticalPoint (𝓡∂ 4) G x := by
  intro hc
  have hd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) j x := h.contMDiff.mdifferentiable (by simp) x
  have hc' : IsCriticalPoint (𝓡∂ 4) (F ∘ j) x :=
    (isCriticalPoint_postcomp_iff (g := fun y => α + β * y)
      ((hF.comp h.contMDiff).mdifferentiable (by simp) x) (by fun_prop)
      (by rw [deriv_const_add, deriv_const_mul_field]; simpa using hβ)).1
      ((show G = (fun y => α + β * y) ∘ F ∘ j from funext hG) ▸ hc)
  refine hx ⟨hF.mdifferentiable (by simp) _, ContinuousLinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := (h.bijective_mfderiv x).2 w
  have h' := hc'.2
  rw [mfderiv_comp x (hF.mdifferentiable (by simp) _) hd] at h'
  exact (DFunLike.congr_fun h' v :)

/-- The critical points over a side which is a height are interior and non-degenerate. -/
theorem isInteriorPoint_nondegenerate (hP : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ P.fn) (hQ : Q.IsHeight)
    {x : Q.cob.bordism.carrier} (hx : IsCriticalPoint (𝓡∂ 4) P.fn (j x)) :
    (𝓡∂ 4).IsInteriorPoint (j x) ∧ IsNondegenerateCriticalPointB (𝓡∂ 4) P.fn (j x) := by
  obtain ⟨φ, hφ, hd, hf⟩ := h.reparam
  have hcomp : φ ∘ Q.fn = P.fn ∘ j := funext fun y => (hf y).symm
  have hjd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) j x := h.contMDiff.mdifferentiable (by simp) x
  have hc : IsCriticalPoint (𝓡∂ 4) Q.fn x := by
    rw [← isCriticalPoint_postcomp_iff (g := φ) (hQ.contMDiff.mdifferentiable (by simp) x)
      (hφ.differentiable (by simp) _) (hd _).ne', hcomp]
    refine ⟨hx.1.comp x hjd, ?_⟩
    rw [mfderiv_comp x hx.1 hjd, hx.2]
    exact ContinuousLinearMap.zero_comp _
  have hint := hQ.isInteriorPoint x hc
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j x :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
      (Filter.Eventually.of_forall fun y => h.contMDiff y) (h.bijective_mfderiv x)
  have hint' : (𝓡∂ 4).IsInteriorPoint (j x) := (hloc.isInteriorPoint_iff (by simp)).1 hint
  refine ⟨hint', ?_⟩
  rw [← isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hloc
    (Filter.Eventually.of_forall fun y => hP y) hint hint', ← hcomp,
    isNondegenerateCriticalPointB_postcomp_iff
      ((hQ.contMDiff x).of_le (WithTop.coe_le_coe.2 le_top))
      (hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hd _).ne']
  exact hQ.nondegenerate x hc

/-- A smooth function of the side, extended by any other, is smooth at the points over which the
side is a neighbourhood. -/
theorem contMDiffAt_extend {G : Q.cob.bordism.carrier → ℝ}
    (hG : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ G) (F : P.cob.bordism.carrier → ℝ)
    {x : Q.cob.bordism.carrier} (hS : S ∈ 𝓝 (j x)) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (extend j G F) (j x) := by
  obtain ⟨U, g, hU, hxU, -, hleft, hg⟩ :=
    HalfSpace.exists_contMDiffOn_leftInverse h.contMDiff (h.bijective_mfderiv x)
      (U₀ := univ) Filter.univ_mem
  obtain ⟨O, hO, rfl⟩ :=
    ((h.contMDiff.continuous.isClosedEmbedding h.injective).isEmbedding.isInducing.isOpen_iff).1 hU
  have hmem : j '' (j ⁻¹' O) ∈ 𝓝 (j x) := by
    refine Filter.mem_of_superset (Filter.inter_mem (hO.mem_nhds hxU) hS) ?_
    rintro _ ⟨hy, hy'⟩
    obtain ⟨w, rfl⟩ := h.range_eq.ge hy'
    exact ⟨w, hy, rfl⟩
  refine ContMDiffAt.congr_of_eventuallyEq
    (((hG.comp_contMDiffOn hg) _ ⟨x, hxU, rfl⟩).contMDiffAt hmem) ?_
  filter_upwards [hmem]
  rintro _ ⟨w, hw, rfl⟩
  simp [h.injective.extend_apply, hleft w hw]

end IsSideVia

variable {P : Piece X X'} {A : Piece X Y} {B : Piece Y X'} {v : ℝ}
  {j₁ : A.cob.bordism.carrier → P.cob.bordism.carrier}
  {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier}

/-- **Gluing on the upper part.**  A height of the upper part which is the old one near the seam
glues with the old function of the lower part to a height of the piece. -/
theorem IsCutVia.exists_glue_right (h : P.IsCutVia A B v j₁ j₂) (hP : P.IsHeight)
    (hA : A.IsHeight) (hB : B.IsHeight) {g : B.cob.bordism.carrier → ℝ}
    (hg : IsHeight ⟨B.cob, g⟩)
    (hseam : ∀ y, ∀ᶠ x in 𝓝 (B.cob.bordism.inEnd y), g x = B.fn x) :
    ∃ g' : P.cob.bordism.carrier → ℝ, IsHeight ⟨P.cob, g'⟩ ∧
      IsCutVia ⟨P.cob, g'⟩ A ⟨B.cob, g⟩ v j₁ j₂ := by
  obtain ⟨φ, hφ, hd, hf⟩ := h.right.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  obtain ⟨hv0, -⟩ := h.mem_Ioo hP hA hB
  have hφ0 : φ 0 = v := by
    rw [← hB.apply_inEnd Y.basepoint, ← hf, ← h.seam, h.fn_seam]
  have hφ1 : φ 1 = 1 := by
    rw [show φ 1 = φ (B.fn (B.cob.bordism.outEnd X'.basepoint)) by rw [hB.apply_outEnd], ← hf,
      h.apply_outEnd, hP.apply_outEnd]
  have hle : ∀ w, v ≤ φ (g w) := fun w => hφ0 ▸ hm.monotone (hg.mem_Icc w).1
  set g' := extend j₂ (φ ∘ g) P.fn
  have hon : ∀ w, g' (j₂ w) = φ (g w) := fun w => h.right.injective.extend_apply _ _ _
  have hoff : ∀ x, P.fn x < v → g' x = P.fn x := fun x hx => by
    refine extend_apply' _ _ _ ?_
    rintro ⟨w, rfl⟩
    exact hx.not_ge (h.right.range_eq.le (mem_range_self w))
  have hemb : Topology.IsEmbedding j₂ :=
    (h.right.contMDiff.continuous.isClosedEmbedding h.right.injective).isEmbedding
  -- the old function on and below the level
  have hev : ∀ x, P.fn x ≤ v → g' =ᶠ[𝓝 x] P.fn := fun x hx => by
    rcases hx.lt_or_eq with hlt | rfl
    · exact Filter.eventually_of_mem
        ((isOpen_Iio.preimage hP.contMDiff.continuous).mem_nhds hlt) hoff
    obtain ⟨y, rfl⟩ : ∃ y, j₂ (B.cob.bordism.inEnd y) = x := by
      obtain ⟨z, hz⟩ := (h.range_seam hA).ge rfl
      exact ⟨z, (h.seam z).symm.trans hz⟩
    have hn := hseam y
    rw [hemb.isInducing.nhds_eq_comap, Filter.eventually_comap] at hn
    filter_upwards [hn] with z hz
    by_cases hzr : z ∈ range j₂
    · obtain ⟨w, rfl⟩ := hzr
      rw [hon, hz w rfl, hf]
    · exact extend_apply' _ _ _ hzr
  have hsm : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ g' := fun x => by
    rcases le_or_gt (P.fn x) v with hx | hx
    · exact (hP.contMDiff x).congr_of_eventuallyEq (hev x hx)
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hx.le
      exact h.right.contMDiffAt_extend (hφ.contMDiff.comp hg.contMDiff) P.fn
        (Filter.mem_of_superset ((isOpen_Ioi.preimage hP.contMDiff.continuous).mem_nhds hx)
          fun y hy => show v ≤ P.fn y from le_of_lt hy)
  have hside₁ : ∀ x, g' x ≤ v ↔ P.fn x ≤ v := fun x => by
    refine ⟨fun hx => ?_, fun hx => (hev x hx).eq_of_nhds.trans_le hx⟩
    by_contra hxv
    obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge (le_of_not_ge hxv)
    have h0 : g w = 0 :=
      le_antisymm (hm.le_iff_le.1 (by rw [← hon, hφ0]; exact hx)) (hg.mem_Icc w).1
    obtain ⟨y, rfl⟩ := (hg.eq_zero_iff w).1 h0
    exact hxv (by rw [← h.seam, h.fn_seam])
  have hside₂ : ∀ x, v ≤ g' x ↔ v ≤ P.fn x := fun x => by
    refine ⟨fun hx => le_of_not_gt fun hxv => ?_, fun hx => ?_⟩
    · rw [hoff x hxv] at hx
      exact hxv.not_ge hx
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hx
      exact (hle w).trans_eq (hon w).symm
  obtain ⟨φ₁, hφ₁, hd₁, hf₁⟩ := h.left.reparam
  have hl : IsSideVia ⟨P.cob, g'⟩ A j₁ {x | g' x ≤ v} :=
    ⟨h.left.contMDiff, h.left.injective, h.left.injective_mfderiv, h.left.preserves,
      h.left.range_eq.trans (Set.ext fun x => (hside₁ x).symm), φ₁, hφ₁, hd₁, fun w =>
      (hev _ (h.left.range_eq.le (mem_range_self w))).eq_of_nhds.trans (hf₁ w)⟩
  have hr : IsSideVia ⟨P.cob, g'⟩ ⟨B.cob, g⟩ j₂ {x | v ≤ g' x} :=
    ⟨h.right.contMDiff, h.right.injective, h.right.injective_mfderiv, h.right.preserves,
      h.right.range_eq.trans (Set.ext fun x => (hside₂ x).symm), φ, hφ, hd, hon⟩
  refine ⟨g', ⟨hsm, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    ⟨hl, hr, h.apply_inEnd, h.apply_outEnd, h.seam, h.homotopic⟩⟩
  · show g' x ∈ Icc (0 : ℝ) 1
    rcases le_or_gt (P.fn x) v with hxv | hxv
    · rw [(hev x hxv).eq_of_nhds]
      exact hP.mem_Icc x
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hxv.le
      rw [hon]
      exact ⟨hv0.le.trans (hle w), hφ1 ▸ hm.monotone (hg.mem_Icc w).2⟩
  · show g' x = 0 ↔ _
    rw [← hP.eq_zero_iff]
    rcases le_or_gt (P.fn x) v with hxv | hxv
    · rw [(hev x hxv).eq_of_nhds]
    · exact ⟨fun e => absurd ((hside₂ x).2 hxv.le) (by rw [e]; exact hv0.not_ge),
        fun e => absurd hxv (by rw [e]; exact hv0.le.not_gt)⟩
  · show g' x = 1 ↔ _
    rw [← hP.eq_one_iff]
    rcases le_or_gt (P.fn x) v with hxv | hxv
    · rw [(hev x hxv).eq_of_nhds]
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hxv.le
      rw [hon, hf]
      conv_lhs => rw [← hφ1, hm.injective.eq_iff]
      conv_rhs => rw [← hφ1, hm.injective.eq_iff, hB.eq_one_iff]
      exact hg.eq_one_iff w
  · rcases le_or_gt (P.fn x) v with hxv | hxv
    · exact hP.isInteriorPoint x ((isCriticalPoint_congr_of_eventuallyEq (hev x hxv)).1 hx)
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hxv.le
      exact (hr.isInteriorPoint_nondegenerate hsm hg hx).1
  · rcases le_or_gt (P.fn x) v with hxv | hxv
    · exact (isNondegenerateCriticalPoint_congr_of_eventuallyEq (hev x hxv)).2
        (hP.nondegenerate x ((isCriticalPoint_congr_of_eventuallyEq (hev x hxv)).1 hx))
    · obtain ⟨w, rfl⟩ : x ∈ range j₂ := h.right.range_eq.ge hxv.le
      exact (hr.isInteriorPoint_nondegenerate hsm hg hx).2

/-- An end of a height has no critical point. -/
theorem IsHeight.not_isCriticalPoint_end {Q : Piece X X'} (hQ : Q.IsHeight)
    {x : Q.cob.bordism.carrier}
    (hx : x ∈ range (Sum.elim Q.cob.bordism.inEnd Q.cob.bordism.outEnd)) :
    ¬ IsCriticalPoint (𝓡∂ 4) Q.fn x := fun hc => by
  rw [Q.cob.bordism.range_sumElim_ends] at hx
  exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1 (hQ.isInteriorPoint x hc) hx

/-- **A new function of the upper part is put in place of the old one.**  Only the piece next to
the seam changes, within every class of its indices. -/
theorem IsCutVia.exists_replace_right (h : P.IsCutVia A B v j₁ j₂) (hP : P.IsHeight)
    (hA : A.IsHeight) (hB : B.IsHeight) {g : B.cob.bordism.carrier → ℝ} (hg : IsHeight ⟨B.cob, g⟩)
    {C : Piece Y Z} {D : Piece Z X'} {u : ℝ} (hC : C.IsHeight) (hD : D.IsHeight)
    {k₁ : C.cob.bordism.carrier → B.cob.bordism.carrier}
    {k₂ : D.cob.bordism.carrier → B.cob.bordism.carrier}
    (h' : IsCutVia ⟨B.cob, g⟩ C D u k₁ k₂) :
    ∃ (g' : P.cob.bordism.carrier → ℝ) (g₁ : B.cob.bordism.carrier → ℝ)
      (c : C.cob.bordism.carrier → ℝ) (u' : ℝ),
      IsHeight ⟨P.cob, g'⟩ ∧ IsHeight ⟨B.cob, g₁⟩ ∧
      IsCutVia ⟨P.cob, g'⟩ A ⟨B.cob, g₁⟩ v j₁ j₂ ∧
      IsCutVia ⟨B.cob, g₁⟩ ⟨C.cob, c⟩ D u' k₁ k₂ ∧
      ∀ s, C.HasIndices s → AreHomotopicIn C.cob s C.fn c := by
  obtain ⟨hu0, hu1⟩ := h'.mem_Ioo hg hC hD
  obtain ⟨φ, hφ, hd, hφ0, hφ1, hblend⟩ := Manifold.exists_endBlend
    B.cob.bordism.isLocalDiffeomorph_inCollar B.cob.bordism.injective_inCollar hB.contMDiff
    hg.contMDiff (fun x => (hB.mem_Icc x).1) (fun x => (hg.mem_Icc x).1) hB.apply_inEnd
    hg.apply_inEnd (fun y => hB.not_isCriticalPoint_end ⟨.inl y, rfl⟩)
    fun y => hg.not_isCriticalPoint_end ⟨.inl y, rfl⟩
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have hφu : 0 < φ u := hφ0 ▸ hm hu0
  obtain ⟨cut, hcs, hcI, hcone, hcU, hno⟩ := hblend ({x | g x < u} ∩ {x | B.fn x < φ u})
    ((isOpen_lt hg.contMDiff.continuous continuous_const).inter
      (isOpen_lt hB.contMDiff.continuous continuous_const))
    fun y => ⟨(hg.apply_inEnd y).trans_lt hu0, (hB.apply_inEnd y).trans_lt hφu⟩
  have hU : ∀ x, cut x ≠ 0 → g x < u ∧ B.fn x < φ u := fun x hx => hcU (subset_tsupport _ hx)
  let g₁ : B.cob.bordism.carrier → ℝ := fun z => (1 - cut z) * φ (g z) + cut z * B.fn z
  have hval : ∀ x, cut x ≠ 0 →
      B.fn x ∈ Icc (0 : ℝ) 1 ∧ (B.fn x = 0 ↔ g x = 0) ∧ (B.fn x = 1 ↔ g x = 1) := fun x hx =>
    ⟨hB.mem_Icc x, (hB.eq_zero_iff x).trans (hg.eq_zero_iff x).symm,
      iff_of_false ((hU x hx).2.trans_le (hφ1 ▸ hm.monotone hu1.le)).ne
        ((hU x hx).1.trans hu1).ne⟩
  have hg₁ : IsHeight ⟨B.cob, g₁⟩ :=
    (HasIndices.blend (P := ⟨B.cob, φ ∘ g⟩) (s := univ)
      ⟨hg.reparam hφ hd hφ0 hφ1, fun _ _ => trivial⟩ hcs hB.contMDiff hcI
      (fun x hx => ⟨(hval x hx).1,
        (hval x hx).2.1.trans ⟨fun e => by simp [comp_apply, e, hφ0],
          fun e => hm.injective (e.trans hφ0.symm)⟩,
        (hval x hx).2.2.trans ⟨fun e => by simp [comp_apply, e, hφ1],
          fun e => hm.injective (e.trans hφ1.symm)⟩⟩)
      fun x hx => by simpa using hno 1 (right_mem_Icc.2 zero_le_one) x hx).1
  have hhi : ∀ x, u ≤ g x → g₁ x = φ (g x) := fun x hx => by
    have : cut x = 0 := by_contra fun h0 => (hU x h0).1.not_ge hx
    simp [g₁, this]
  have hlo : ∀ x, g x < u → g₁ x < φ u := fun x hx => by
    by_cases h0 : cut x = 0
    · simpa [g₁, h0] using hm hx
    · exact (convex_Iio (φ u)) (show φ (g x) ∈ Iio (φ u) from hm hx) (hU x h0).2
        (sub_nonneg.2 (hcI x).2) (hcI x).1 (by ring)
  have hside₁ : ∀ x, g₁ x ≤ φ u ↔ g x ≤ u := fun x => by
    rcases lt_or_ge (g x) u with hx | hx
    · exact iff_of_true (hlo x hx).le hx.le
    · rw [hhi x hx, hm.le_iff_le]
  have hside₂ : ∀ x, φ u ≤ g₁ x ↔ u ≤ g x := fun x => by
    rcases lt_or_ge (g x) u with hx | hx
    · exact iff_of_false (hlo x hx).not_ge hx.not_ge
    · rw [hhi x hx, hm.le_iff_le]
  obtain ⟨g', hg', hcut⟩ := h.exists_glue_right hP hA hB hg₁ fun y =>
    (hcone y).mono fun x hx => by simp [g₁, hx]
  -- the piece next to the seam
  obtain ⟨χ, hχ, hχd, hχf⟩ := h'.left.reparam
  obtain ⟨ξ, hξ, hξd, hξf⟩ := h'.right.reparam
  have hχ0 : χ 0 = 0 := by
    rw [show χ 0 = χ (C.fn (C.cob.bordism.inEnd Y.basepoint)) by rw [hC.apply_inEnd], ← hχf,
      h'.apply_inEnd, hg.apply_inEnd]
  have hχ1 : χ 1 = u := by rw [← hC.apply_outEnd Z.basepoint, ← hχf, h'.fn_seam]
  let c : C.cob.bordism.carrier → ℝ := fun x => (φ u)⁻¹ * g₁ (k₁ x)
  let θ : ℝ → ℝ := fun t => (φ u)⁻¹ * φ (χ t)
  have hθd : ∀ t, 0 < deriv θ t := fun t => by
    have hdz : HasDerivAt θ ((φ u)⁻¹ * (deriv φ (χ t) * deriv χ t)) t :=
      (((hφ.differentiable (by simp) _).hasDerivAt.comp t
        (hχ.differentiable (by simp) t).hasDerivAt).const_mul (φ u)⁻¹)
    rw [hdz.deriv]
    exact mul_pos (inv_pos.2 hφu) (mul_pos (hd _) (hχd t))
  have hHom : ∀ s, C.HasIndices s → AreHomotopicIn C.cob s C.fn c := fun s hs => by
    have hceq : c = fun z => (1 - cut (k₁ z)) * θ (C.fn z) +
        cut (k₁ z) * ((φ u)⁻¹ * B.fn (k₁ z)) := funext fun z => by
      simp only [c, g₁, θ, ← hχf]
      ring
    rw [hceq]
    refine areHomotopicIn_blend (θ := θ) (κ := fun z => cut (k₁ z))
      (e := fun z => (φ u)⁻¹ * B.fn (k₁ z)) (contDiff_const.mul (hφ.comp hχ)) hθd
      (by simp [θ, hχ0, hφ0]) (by simp [θ, hχ1, hφu.ne'])
      (hcs.comp h'.left.contMDiff)
      (contMDiff_const.mul (hB.contMDiff.comp h'.left.contMDiff)) (fun x => hcI _)
      (fun x hx => ?_) (fun b hb x hx => ?_) hs
    · obtain ⟨hgu, hfu⟩ := hU _ hx
      have hlt : (φ u)⁻¹ * B.fn (k₁ x) < 1 := by rwa [inv_mul_lt_one₀ hφu]
      refine ⟨⟨mul_nonneg (inv_pos.2 hφu).le (hB.mem_Icc _).1, hlt.le⟩, ?_, iff_of_false hlt.ne
        fun e => ?_⟩
      · have hg0 : g (k₁ x) = 0 ↔ C.fn x = 0 := by
          rw [show g (k₁ x) = χ (C.fn x) from hχf x]
          conv_lhs => rw [← hχ0, (strictMono_of_deriv_pos hχd).injective.eq_iff]
        rw [mul_eq_zero, or_iff_right (inv_ne_zero hφu.ne'), (hval _ hx).2.1, hg0]
      · rw [show g (k₁ x) = χ (C.fn x) from hχf x, e, hχ1] at hgu
        exact lt_irrefl u hgu
    · refine h'.left.not_isCriticalPoint_affine (α := 0) (β := (φ u)⁻¹)
        (F := fun z => (1 - b * cut z) * φ (g z) + b * cut z * B.fn z)
        (((contMDiff_const.sub (contMDiff_const.mul hcs)).mul (hφ.contMDiff.comp hg.contMDiff)).add
          ((contMDiff_const.mul hcs).mul hB.contMDiff)) (inv_ne_zero hφu.ne')
        (fun z => ?_)
        (hno b hb _ (tsupport_comp_subset_preimage cut h'.left.contMDiff.continuous hx))
      simp only [θ, ← hχf]
      ring
  refine ⟨g', g₁, c, φ u, hg', hg₁, hcut, ⟨?_, ?_, h'.apply_inEnd, h'.apply_outEnd, h'.seam,
    h'.homotopic⟩, hHom⟩
  · exact ⟨h'.left.contMDiff, h'.left.injective, h'.left.injective_mfderiv, h'.left.preserves,
      h'.left.range_eq.trans (Set.ext fun x => (hside₁ x).symm), fun t => φ u * t,
      contDiff_const.mul contDiff_id, fun t => by rw [deriv_const_mul_field]; simpa using hφu,
      fun x => by simp [c, mul_inv_cancel_left₀ hφu.ne']⟩
  · refine ⟨h'.right.contMDiff, h'.right.injective, h'.right.injective_mfderiv, h'.right.preserves,
      h'.right.range_eq.trans (Set.ext fun x => (hside₂ x).symm), φ ∘ ξ, hφ.comp hξ, fun t => ?_,
      fun x => ?_⟩
    · rw [deriv_comp t (hφ.differentiable (by simp) _) (hξ.differentiable (by simp) t)]
      exact mul_pos (hd _) (hξd t)
    · exact (hhi _ (h'.right.range_eq.le (mem_range_self x))).trans (congrArg φ (hξf x))

/-- **Gluing on the lower part.**  A height of the lower part which is the old one near the seam
glues with the old function of the upper part to a height of the piece. -/
theorem IsCutVia.exists_glue_left (h : P.IsCutVia A B v j₁ j₂) (hP : P.IsHeight)
    (hA : A.IsHeight) (hB : B.IsHeight) {g : A.cob.bordism.carrier → ℝ}
    (hg : IsHeight ⟨A.cob, g⟩)
    (hseam : ∀ y, ∀ᶠ x in 𝓝 (A.cob.bordism.outEnd y), g x = A.fn x) :
    ∃ g' : P.cob.bordism.carrier → ℝ, IsHeight ⟨P.cob, g'⟩ ∧
      IsCutVia ⟨P.cob, g'⟩ ⟨A.cob, g⟩ B v j₁ j₂ := by
  obtain ⟨φ, hφ, hd, hf⟩ := h.left.reparam
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  obtain ⟨-, hv1⟩ := h.mem_Ioo hP hA hB
  have hφ1 : φ 1 = v := by rw [← hA.apply_outEnd Y.basepoint, ← hf, h.fn_seam]
  have hφ0 : φ 0 = 0 := by
    rw [show φ 0 = φ (A.fn (A.cob.bordism.inEnd X.basepoint)) by rw [hA.apply_inEnd], ← hf,
      h.apply_inEnd, hP.apply_inEnd]
  have hle : ∀ w, φ (g w) ≤ v := fun w => hφ1 ▸ hm.monotone (hg.mem_Icc w).2
  set g' := extend j₁ (φ ∘ g) P.fn
  have hon : ∀ w, g' (j₁ w) = φ (g w) := fun w => h.left.injective.extend_apply _ _ _
  have hoff : ∀ x, v < P.fn x → g' x = P.fn x := fun x hx => by
    refine extend_apply' _ _ _ ?_
    rintro ⟨w, rfl⟩
    exact hx.not_ge (h.left.range_eq.le (mem_range_self w))
  have hemb : Topology.IsEmbedding j₁ :=
    (h.left.contMDiff.continuous.isClosedEmbedding h.left.injective).isEmbedding
  -- the old function on and above the level
  have hev : ∀ x, v ≤ P.fn x → g' =ᶠ[𝓝 x] P.fn := fun x hx => by
    rcases hx.lt_or_eq with hlt | rfl
    · exact Filter.eventually_of_mem
        ((isOpen_Ioi.preimage hP.contMDiff.continuous).mem_nhds hlt) hoff
    obtain ⟨y, rfl⟩ := (h.range_seam hA).ge rfl
    have hn := hseam y
    rw [hemb.isInducing.nhds_eq_comap, Filter.eventually_comap] at hn
    filter_upwards [hn] with z hz
    by_cases hzr : z ∈ range j₁
    · obtain ⟨w, rfl⟩ := hzr
      rw [hon, hz w rfl, hf]
    · exact extend_apply' _ _ _ hzr
  have hsm : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ g' := fun x => by
    rcases le_or_gt v (P.fn x) with hx | hx
    · exact (hP.contMDiff x).congr_of_eventuallyEq (hev x hx)
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hx.le
      exact h.left.contMDiffAt_extend (hφ.contMDiff.comp hg.contMDiff) P.fn
        (Filter.mem_of_superset ((isOpen_Iio.preimage hP.contMDiff.continuous).mem_nhds hx)
          fun y hy => show P.fn y ≤ v from le_of_lt hy)
  have hside₂ : ∀ x, v ≤ g' x ↔ v ≤ P.fn x := fun x => by
    refine ⟨fun hx => ?_, fun hx => hx.trans_eq (hev x hx).eq_of_nhds.symm⟩
    by_contra hxv
    obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge (le_of_not_ge hxv)
    have h1 : g w = 1 :=
      le_antisymm (hg.mem_Icc w).2 (hm.le_iff_le.1 (by rw [← hon, hφ1]; exact hx))
    obtain ⟨y, rfl⟩ := (hg.eq_one_iff w).1 h1
    exact hxv (h.fn_seam y).ge
  have hside₁ : ∀ x, g' x ≤ v ↔ P.fn x ≤ v := fun x => by
    refine ⟨fun hx => le_of_not_gt fun hxv => ?_, fun hx => ?_⟩
    · rw [hoff x hxv] at hx
      exact hxv.not_ge hx
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hx
      exact (hon w).trans_le (hle w)
  obtain ⟨φ₂, hφ₂, hd₂, hf₂⟩ := h.right.reparam
  have hr : IsSideVia ⟨P.cob, g'⟩ B j₂ {x | v ≤ g' x} :=
    ⟨h.right.contMDiff, h.right.injective, h.right.injective_mfderiv, h.right.preserves,
      h.right.range_eq.trans (Set.ext fun x => (hside₂ x).symm), φ₂, hφ₂, hd₂, fun w =>
      (hev _ (h.right.range_eq.le (mem_range_self w))).eq_of_nhds.trans (hf₂ w)⟩
  have hl : IsSideVia ⟨P.cob, g'⟩ ⟨A.cob, g⟩ j₁ {x | g' x ≤ v} :=
    ⟨h.left.contMDiff, h.left.injective, h.left.injective_mfderiv, h.left.preserves,
      h.left.range_eq.trans (Set.ext fun x => (hside₁ x).symm), φ, hφ, hd, hon⟩
  refine ⟨g', ⟨hsm, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    ⟨hl, hr, h.apply_inEnd, h.apply_outEnd, h.seam, h.homotopic⟩⟩
  · show g' x ∈ Icc (0 : ℝ) 1
    rcases le_or_gt v (P.fn x) with hxv | hxv
    · rw [(hev x hxv).eq_of_nhds]
      exact hP.mem_Icc x
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hxv.le
      rw [hon]
      exact ⟨hφ0 ▸ hm.monotone (hg.mem_Icc w).1, (hle w).trans hv1.le⟩
  · show g' x = 0 ↔ _
    rw [← hP.eq_zero_iff]
    rcases le_or_gt v (P.fn x) with hxv | hxv
    · rw [(hev x hxv).eq_of_nhds]
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hxv.le
      rw [hon, hf]
      conv_lhs => rw [← hφ0, hm.injective.eq_iff]
      conv_rhs => rw [← hφ0, hm.injective.eq_iff, hA.eq_zero_iff]
      exact hg.eq_zero_iff w
  · show g' x = 1 ↔ _
    rw [← hP.eq_one_iff]
    rcases le_or_gt v (P.fn x) with hxv | hxv
    · rw [(hev x hxv).eq_of_nhds]
    · exact ⟨fun e => absurd ((hside₁ x).2 hxv.le) (by rw [e]; exact hv1.not_ge),
        fun e => absurd hxv (by rw [e]; exact hv1.le.not_gt)⟩
  · rcases le_or_gt v (P.fn x) with hxv | hxv
    · exact hP.isInteriorPoint x ((isCriticalPoint_congr_of_eventuallyEq (hev x hxv)).1 hx)
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hxv.le
      exact (hl.isInteriorPoint_nondegenerate hsm hg hx).1
  · rcases le_or_gt v (P.fn x) with hxv | hxv
    · exact (isNondegenerateCriticalPoint_congr_of_eventuallyEq (hev x hxv)).2
        (hP.nondegenerate x ((isCriticalPoint_congr_of_eventuallyEq (hev x hxv)).1 hx))
    · obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq.ge hxv.le
      exact (hl.isInteriorPoint_nondegenerate hsm hg hx).2

/-- **A new function of the lower part is put in place of the old one.**  Only the piece next to
the seam changes, within every class of its indices. -/
theorem IsCutVia.exists_replace_left (h : P.IsCutVia A B v j₁ j₂) (hP : P.IsHeight)
    (hA : A.IsHeight) (hB : B.IsHeight) {g : A.cob.bordism.carrier → ℝ} (hg : IsHeight ⟨A.cob, g⟩)
    {C : Piece X Z} {D : Piece Z Y} {u : ℝ} (hC : C.IsHeight) (hD : D.IsHeight)
    {k₁ : C.cob.bordism.carrier → A.cob.bordism.carrier}
    {k₂ : D.cob.bordism.carrier → A.cob.bordism.carrier}
    (h' : IsCutVia ⟨A.cob, g⟩ C D u k₁ k₂) :
    ∃ (g' : P.cob.bordism.carrier → ℝ) (g₁ : A.cob.bordism.carrier → ℝ)
      (d : D.cob.bordism.carrier → ℝ) (u' : ℝ),
      IsHeight ⟨P.cob, g'⟩ ∧ IsHeight ⟨A.cob, g₁⟩ ∧
      IsCutVia ⟨P.cob, g'⟩ ⟨A.cob, g₁⟩ B v j₁ j₂ ∧
      IsCutVia ⟨A.cob, g₁⟩ C ⟨D.cob, d⟩ u' k₁ k₂ ∧
      ∀ s, D.HasIndices s → AreHomotopicIn D.cob s D.fn d := by
  obtain ⟨hu0, hu1⟩ := h'.mem_Ioo hg hC hD
  obtain ⟨φ, hφ, hd, hφ0, hφ1, hblend⟩ := Manifold.exists_endBlend_one
    A.cob.bordism.isLocalDiffeomorph_outCollar A.cob.bordism.injective_outCollar hA.contMDiff
    hg.contMDiff (fun x => (hA.mem_Icc x).2) (fun x => (hg.mem_Icc x).2) hA.apply_outEnd
    hg.apply_outEnd (fun y => hA.not_isCriticalPoint_end ⟨.inr y, rfl⟩)
    fun y => hg.not_isCriticalPoint_end ⟨.inr y, rfl⟩
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have hφu : φ u < 1 := hφ1 ▸ hm hu1
  have hφu' : 0 < 1 - φ u := sub_pos.2 hφu
  obtain ⟨cut, hcs, hcI, hcone, hcU, hno⟩ := hblend ({x | u < g x} ∩ {x | φ u < A.fn x})
    ((isOpen_lt continuous_const hg.contMDiff.continuous).inter
      (isOpen_lt continuous_const hA.contMDiff.continuous))
    fun y => ⟨hu1.trans_eq (hg.apply_outEnd y).symm, hφu.trans_eq (hA.apply_outEnd y).symm⟩
  have hU : ∀ x, cut x ≠ 0 → u < g x ∧ φ u < A.fn x := fun x hx => hcU (subset_tsupport _ hx)
  let g₁ : A.cob.bordism.carrier → ℝ := fun z => (1 - cut z) * φ (g z) + cut z * A.fn z
  have hval : ∀ x, cut x ≠ 0 →
      A.fn x ∈ Icc (0 : ℝ) 1 ∧ (A.fn x = 0 ↔ g x = 0) ∧ (A.fn x = 1 ↔ g x = 1) := fun x hx =>
    ⟨hA.mem_Icc x, iff_of_false ((hφ0 ▸ (hm hu0).le).trans_lt (hU x hx).2).ne'
        (hu0.trans (hU x hx).1).ne', (hA.eq_one_iff x).trans (hg.eq_one_iff x).symm⟩
  have hg₁ : IsHeight ⟨A.cob, g₁⟩ :=
    (HasIndices.blend (P := ⟨A.cob, φ ∘ g⟩) (s := univ)
      ⟨hg.reparam hφ hd hφ0 hφ1, fun _ _ => trivial⟩ hcs hA.contMDiff hcI
      (fun x hx => ⟨(hval x hx).1,
        (hval x hx).2.1.trans ⟨fun e => by simp [comp_apply, e, hφ0],
          fun e => hm.injective (e.trans hφ0.symm)⟩,
        (hval x hx).2.2.trans ⟨fun e => by simp [comp_apply, e, hφ1],
          fun e => hm.injective (e.trans hφ1.symm)⟩⟩)
      fun x hx => by simpa using hno 1 (right_mem_Icc.2 zero_le_one) x hx).1
  have hlo : ∀ x, g x ≤ u → g₁ x = φ (g x) := fun x hx => by
    have : cut x = 0 := by_contra fun h0 => (hU x h0).1.not_ge hx
    simp [g₁, this]
  have hhi : ∀ x, u < g x → φ u < g₁ x := fun x hx => by
    by_cases h0 : cut x = 0
    · simpa [g₁, h0] using hm hx
    · exact (convex_Ioi (φ u)) (show φ (g x) ∈ Ioi (φ u) from hm hx) (hU x h0).2
        (sub_nonneg.2 (hcI x).2) (hcI x).1 (by ring)
  have hside₁ : ∀ x, g₁ x ≤ φ u ↔ g x ≤ u := fun x => by
    rcases lt_or_ge u (g x) with hx | hx
    · exact iff_of_false (hhi x hx).not_ge hx.not_ge
    · rw [hlo x hx, hm.le_iff_le]
  have hside₂ : ∀ x, φ u ≤ g₁ x ↔ u ≤ g x := fun x => by
    rcases lt_or_ge u (g x) with hx | hx
    · exact iff_of_true (hhi x hx).le hx.le
    · rw [hlo x hx, hm.le_iff_le]
  obtain ⟨g', hg', hcut⟩ := h.exists_glue_left hP hA hB hg₁ fun y =>
    (hcone y).mono fun x hx => by simp [g₁, hx]
  -- the piece next to the seam
  obtain ⟨χ, hχ, hχd, hχf⟩ := h'.right.reparam
  obtain ⟨ξ, hξ, hξd, hξf⟩ := h'.left.reparam
  have hχ0 : χ 0 = u := by
    rw [← hD.apply_inEnd Z.basepoint, ← hχf, ← h'.seam, h'.fn_seam]
  have hχ1 : χ 1 = 1 := by
    rw [show χ 1 = χ (D.fn (D.cob.bordism.outEnd Y.basepoint)) by rw [hD.apply_outEnd], ← hχf,
      h'.apply_outEnd, hg.apply_outEnd]
  let d : D.cob.bordism.carrier → ℝ := fun x => (1 - φ u)⁻¹ * (g₁ (k₂ x) - φ u)
  let θ : ℝ → ℝ := fun t => (1 - φ u)⁻¹ * (φ (χ t) - φ u)
  have hθd : ∀ t, 0 < deriv θ t := fun t => by
    have hdz : HasDerivAt θ ((1 - φ u)⁻¹ * (deriv φ (χ t) * deriv χ t)) t :=
      ((((hφ.differentiable (by simp) _).hasDerivAt.comp t
        (hχ.differentiable (by simp) t).hasDerivAt).sub_const (φ u)).const_mul (1 - φ u)⁻¹)
    rw [hdz.deriv]
    exact mul_pos (inv_pos.2 hφu') (mul_pos (hd _) (hχd t))
  have hHom : ∀ s, D.HasIndices s → AreHomotopicIn D.cob s D.fn d := fun s hs => by
    have hdeq : d = fun z => (1 - cut (k₂ z)) * θ (D.fn z) +
        cut (k₂ z) * ((1 - φ u)⁻¹ * (A.fn (k₂ z) - φ u)) := funext fun z => by
      simp only [d, g₁, θ, ← hχf]
      ring
    rw [hdeq]
    refine areHomotopicIn_blend (θ := θ) (κ := fun z => cut (k₂ z))
      (e := fun z => (1 - φ u)⁻¹ * (A.fn (k₂ z) - φ u))
      (contDiff_const.mul ((hφ.comp hχ).sub contDiff_const)) hθd
      (by simp [θ, hχ0]) (by simp [θ, hχ1, hφ1, hφu'.ne']) (hcs.comp h'.right.contMDiff)
      (contMDiff_const.mul ((hA.contMDiff.comp h'.right.contMDiff).sub contMDiff_const))
      (fun x => hcI _) (fun x hx => ?_) (fun b hb x hx => ?_) hs
    · obtain ⟨hgu, hfu⟩ := hU _ hx
      have hpos : 0 < (1 - φ u)⁻¹ * (A.fn (k₂ x) - φ u) :=
        mul_pos (inv_pos.2 hφu') (sub_pos.2 hfu)
      refine ⟨⟨hpos.le, ?_⟩, iff_of_false hpos.ne' fun e => ?_, ?_⟩
      · rw [inv_mul_le_one₀ hφu']
        linarith [(hA.mem_Icc (k₂ x)).2]
      · rw [show g (k₂ x) = χ (D.fn x) from hχf x, e, hχ0] at hgu
        exact lt_irrefl u hgu
      · have hg1 : g (k₂ x) = 1 ↔ D.fn x = 1 := by
          rw [show g (k₂ x) = χ (D.fn x) from hχf x]
          conv_lhs => rw [← hχ1, (strictMono_of_deriv_pos hχd).injective.eq_iff]
        rw [inv_mul_eq_one₀ hφu'.ne', ← hg1, ← (hval _ hx).2.2]
        constructor <;> intro e <;> linarith
    · refine h'.right.not_isCriticalPoint_affine (α := -((1 - φ u)⁻¹ * φ u)) (β := (1 - φ u)⁻¹)
        (F := fun z => (1 - b * cut z) * φ (g z) + b * cut z * A.fn z)
        (((contMDiff_const.sub (contMDiff_const.mul hcs)).mul (hφ.contMDiff.comp hg.contMDiff)).add
          ((contMDiff_const.mul hcs).mul hA.contMDiff)) (inv_ne_zero hφu'.ne') (fun z => ?_)
        (hno b hb _ (tsupport_comp_subset_preimage cut h'.right.contMDiff.continuous hx))
      simp only [θ, ← hχf]
      ring
  refine ⟨g', g₁, d, φ u, hg', hg₁, hcut, ⟨?_, ?_, h'.apply_inEnd, h'.apply_outEnd, h'.seam,
    h'.homotopic⟩, hHom⟩
  · refine ⟨h'.left.contMDiff, h'.left.injective, h'.left.injective_mfderiv, h'.left.preserves,
      h'.left.range_eq.trans (Set.ext fun x => (hside₁ x).symm), φ ∘ ξ, hφ.comp hξ, fun t => ?_,
      fun x => ?_⟩
    · rw [deriv_comp t (hφ.differentiable (by simp) _) (hξ.differentiable (by simp) t)]
      exact mul_pos (hd _) (hξd t)
    · exact (hlo _ (h'.left.range_eq.le (mem_range_self x))).trans (congrArg φ (hξf x))
  · exact ⟨h'.right.contMDiff, h'.right.injective, h'.right.injective_mfderiv, h'.right.preserves,
      h'.right.range_eq.trans (Set.ext fun x => (hside₂ x).symm), fun t => φ u + (1 - φ u) * t,
      contDiff_const.add (contDiff_const.mul contDiff_id),
      fun t => by rw [deriv_const_add, deriv_const_mul_field]; simpa using hφu',
      fun x => by simp [d, mul_inv_cancel_left₀ hφu'.ne']⟩

end FloerAnalysis.Piece

end
