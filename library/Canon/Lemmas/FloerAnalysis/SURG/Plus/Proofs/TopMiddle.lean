/-
The middle family at the first top: periodic jumps, and the label across the middle line.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxClasses
import Canon.Lemmas.FloerAnalysis.SURG.Plus.TopClasses
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopLenses
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopTorus

/-!
# Jumps across the middle family

The periodic classes of the lenses at the first top have along each middle circle one jump, the
difference of the values beside it: in the bands any integer, on the torus zero.  And the segment
between the two label points of the middle line reads the jump there as the first label entry.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.sub_eq_of_hasJump_middle`: the label is the jump.
* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.hasMiddleJumps_topFirst`: all jumps are taken.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  (F : TriangleFrame S t) {ε : ℝ}

/-- The angle of the middle curve of the torus between its two label points. -/
def middleAngle (ε : ℝ) : ℝ :=
  squeeze (1 / 8) ε (3 / 20) * (2 * π)

/-- The point between the two label points. -/
theorem middleSystem_last_middleAngle (hε : 0 < ε) (hε' : ε ≤ 1) :
    F.middleSystem hε hε' (Fin.last t) (Circle.exp (middleAngle ε)) =
      F.squeezedTorus ε (3 / 20, 3 / 20) := by
  rw [middleAngle, (F.line_exp hε hε' (3 / 20) 0).2.1]
  norm_num

/-- **The label across the middle line is minus the jump there.** -/
theorem sub_eq_of_hasJump_middle (hε : 0 < ε) (hε' : ε ≤ 1) (hε2 : ε < 1 / 2)
    (hr : ε ≤ F.radius) {C : Set S} {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) (hCc : IsClosed C)
    (hC : C ⊆ ⋃ a ∈ ({0}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) {n : ℤ}
    (hn : HasJump f (F.middleSystem hε hε' (Fin.last t)) (middleAngle ε) n) :
    f (F.labelPoint ε 1) - f (F.labelPoint ε 0) = n := by
  have hη : (0 : ℝ) < 1 / 8 := by norm_num
  have hη' : (1 / 8 : ℝ) < 1 / 2 := by norm_num
  have hb := F.isCurveFamily_auxFamilies hε hε' hε2 hr 2
  set g := (squeezeHomeo (η := 1 / 8) hη hη' hε hε').symm with hg
  set θ := middleAngle ε with hθ
  have hsq : ∀ r : ℝ, squeeze (1 / 8) ε (g r) = r := fun r =>
    (squeezeHomeo (η := 1 / 8) hη hη' hε hε').apply_symm_apply r
  have hgu : g (θ / (2 * π)) = 3 / 20 := by
    rw [hθ, middleAngle, mul_div_cancel_right₀ _ Real.two_pi_pos.ne',
      ← squeezeHomeo_apply hη hη' hε hε' (3 / 20 : ℝ), hg, Homeomorph.symm_apply_apply]
  have hgd : HasDerivAt g (deriv g (θ / (2 * π))) (θ / (2 * π)) :=
    ((contDiff_squeezeHomeo_symm hη hη' hε hε').differentiable (by simp) _).hasDerivAt
  have hgpos : 0 < deriv g (θ / (2 * π)) := by
    have h := (((contDiff_squeeze hη hη').differentiable (by simp) _).hasDerivAt.comp _ hgd).unique
      ((hasDerivAt_id' (θ / (2 * π))).congr_of_eventuallyEq (Eventually.of_forall hsq))
    exact pos_of_mul_pos_right (h ▸ one_pos)
      (hε.trans_le (le_deriv_squeeze hη hη' hε' _)).le
  have hγd : HasDerivAt (fun φ : ℝ => g (φ / (2 * π)))
      (deriv g (θ / (2 * π)) * (1 / (2 * π))) θ :=
    hgd.comp θ (by simpa using (hasDerivAt_id' θ).div_const (2 * π))
  have hseg : ∀ r ∈ Icc (-(1 / 100) : ℝ) (1 / 100),
      ((3 / 20 : ℝ), 3 / 20 + r) ∈ TorusModel.bands (1 / 8) ∧
      ∀ a ∈ ({0}ᶜ : Set (Fin 4)), (a = 2 → r ≠ 0) → ∀ m : ℤ,
        auxAlong a * (3 / 20) + auxAcross a * (3 / 20 + r) ≠ auxOffset a + m := by
    intro r hr'
    refine ⟨mem_bands_of_coord (Or.inl rfl), fun a ha hr0 m => ?_⟩
    obtain ⟨hr1, hr2⟩ := hr'
    fin_cases a
    · exact absurd rfl ha
    · exact ne_add_intCast_of_mem_Ioo 0 (by norm_num [auxAlong, auxAcross, auxOffset]) m
    · rcases lt_or_gt_of_ne (hr0 rfl) with h | h
      · refine ne_add_intCast_of_mem_Ioo (-1) ⟨?_, ?_⟩ m <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
      · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ m <;>
          norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
    · refine ne_add_intCast_of_mem_Ioo 0 ⟨?_, ?_⟩ m <;>
        norm_num [auxAlong, auxAcross, auxOffset] <;> linarith
  -- near the point only the middle circle of the torus
  set K := (⋃ a ∈ ({0, 2}ᶜ : Set (Fin 4)), circleSet (F.auxFamilies hε hε' a)) ∪
    ⋃ k ∈ {k | k ≠ Fin.last t}, range (F.auxFamilies hε hε' 2 k) with hK
  have hKc : IsClosed K :=
    ((Set.toFinite _).isClosed_biUnion fun a _ => isClosed_iUnion_of_finite fun k =>
        (isCompact_range ((F.isCurveFamily_auxFamilies hε hε' hε2 hr a).continuous k)).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun k _ => (isCompact_range (hb.continuous k)).isClosed)
  have hpt : F.middleSystem hε hε' (Fin.last t) (Circle.exp θ) ∉ K := by
    rintro (h | h)
    · rw [hθ, F.middleSystem_last_middleAngle hε hε'] at h
      obtain ⟨hbd, hl⟩ := hseg 0 ⟨by norm_num, by norm_num⟩
      refine F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := ({0, 2}ᶜ : Set (Fin 4)))
        (by simpa using hbd) (fun a ha m => ?_) h
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ha
      simpa using hl a ha.1 (fun e => absurd e ha.2) m
    · obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hb.disjoint hk) hkm (mem_range_self (f := F.auxFamilies hε hε' 2
        (Fin.last t)) _)
  have hloc : ∀ᶠ y in 𝓝 (F.middleSystem hε hε' (Fin.last t) (Circle.exp θ)),
      y ∈ C → y ∈ range (F.middleSystem hε hε' (Fin.last t)) := by
    filter_upwards [hKc.isOpen_compl.mem_nhds hpt] with y hy hyC
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hC hyC)
    obtain rfl : a = 2 := by_contra fun ha2 =>
      hy (Or.inl (mem_iUnion₂.2 ⟨a, fun e => e.elim ha ha2, hya⟩))
    obtain ⟨k, hk⟩ := mem_iUnion.1 hya
    obtain rfl : k = Fin.last t := by_contra fun hne => hy (Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩))
    exact hk
  have hp : ∀ r ∈ Icc (-(1 / 100) : ℝ) (1 / 100),
      squeezePair ε ((3 / 20 : ℝ), 3 / 20 + r) ∈ cross F.radius := fun r hr' =>
    squeezePair_mem_cross hε (by linarith) (hseg r hr').1
  have key := Plus.sub_eq_of_hasJump_coords (P := F.squeezedTorus ε) hCc hf
    (hb.injective (Fin.last t)) (hb.contMDiff _) (hb.velocity_ne_zero _) hn hloc
    (γ := fun φ => (g (φ / (2 * π)), 3 / 10 - g (φ / (2 * π))))
    (hγd.prodMk (hγd.const_sub _)) (fun φ => by
      show F.middleSystem hε hε' (Fin.last t) (Circle.exp φ) = _
      have h := (F.line_exp hε hε' (g (φ / (2 * π))) 0).2.1
      rw [hsq, div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h
      rw [h]
      norm_num)
    (e := (0, 1)) (τ := 1 / 100)
  simp only [hgu, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero] at key
  norm_num at key
  have h0 := hp 0 ⟨by norm_num, by norm_num⟩
  norm_num at h0
  simp only [labelPoint, labelCoord_values]
  have hP : ∀ p : ℝ × ℝ, p = (3 / 20, 3 / 20) →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) p ∧
      0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) p ((1 : ℝ), (0 : ℝ)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (F.squeezedTorus ε) p ((0 : ℝ), (1 : ℝ))) := by
    rintro _ rfl
    exact ⟨(F.squeezedTorus_pos hε hε' h0).1.mdifferentiableAt (by simp),
      (F.squeezedTorus_pos hε hε' h0).2⟩
  have hγ0 : (g (θ / (2 * π)), 3 / 10 - g (θ / (2 * π))) = ((3 / 20 : ℝ), (3 / 20 : ℝ)) := by
    rw [hgu]; norm_num
  refine key (hP _ rfl).1 (hP _ hγ0).2 (mul_pos hgpos (by positivity)) ?_ ?_
  · intro r hr'
    exact ((F.squeezedTorus_pos hε hε' (hp r ⟨by linarith [hr'.1], by linarith [hr'.2]⟩)).1
      |>.contMDiffAt.continuousAt.comp
      (f := fun r : ℝ => ((3 / 20 : ℝ), 3 / 20 + r)) (by fun_prop)).continuousWithinAt
  · intro r hr1 hr2 hr0 hrC
    obtain ⟨hbd, hl⟩ := hseg r ⟨by linarith, by linarith⟩
    exact F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := ({0}ᶜ : Set (Fin 4))) hbd
      (fun a ha m => hl a ha (fun _ => hr0) m) (hC hrC)

namespace IsSmall

variable {F} [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {hε : 0 < ε}
  {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include h hε16 hεr hS hc

/-- **The periodic classes at the first top take all jumps across the middle circles of the
bands**, and none across that of the torus. -/
theorem hasMiddleJumps_topFirst :
    Plus.HasMiddleJumps F.meridianSystem (F.middleSystem hε hε') F.base (Fin.last t)
      ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ := by
  have : CompactSpace S := hS.compactSpace
  have hr := h.le_radius
  have hε2 : ε < 1 / 2 := by linarith
  intro n hn
  obtain ⟨φ, f, hf, hμ, hbase, hband, hout⟩ :=
    h.exists_periodicClass_topFirst hε16 hεr hS hc fun i => -n i.castSucc
  refine ⟨φ, f, hf, hμ, hbase, ?_⟩
  have ha := F.isCurveFamily_auxFamilies hε hε' hε2 hr 1
  have hb := F.isCurveFamily_auxFamilies hε hε' hε2 hr 2
  have hca : ∀ k, IsClosed ((range ∘ F.meridianSystem) k) := fun k =>
    (isCompact_range (ha.continuous k)).isClosed
  have hcb : ∀ k, IsClosed ((range ∘ F.middleSystem hε hε') k) := fun k =>
    (isCompact_range (hb.continuous k)).isClosed
  set C := circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε') with hC
  have hCc : IsClosed C := (isClosed_iUnion_of_finite hca).union (isClosed_iUnion_of_finite hcb)
  have hconst : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u := fun u hu v hv =>
    hf.eq_of_mem_connectedComponentIn hca hcb hu hv
  obtain ⟨-, -, s, r, -, -, hs, hr', -, hjump⟩ := exists_boundary_jumps ha hb hf
  -- one jump along each circle
  have hone : ∀ k, ∃ m : ℤ, ∀ θ, (∀ j, F.middleSystem hε hε' k (Circle.exp θ) ∉
      range (F.meridianSystem j)) → HasJump f (F.middleSystem hε hε' k) θ m := fun k => by
    have e : Circle.exp (s k) = Circle.exp (r k) :=
      congrFun ((isClosedEmbedding_mk_curves hb).injective (hs.trans hr'.symm)) k
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.symm
    exact ⟨m, fun θ hθ => by
      have := hjump k θ hθ
      rwa [hm, DomainDetermines.crossCount_add_int_mul] at this⟩
  intro k θ hθ
  obtain ⟨m, hm⟩ := hone k
  suffices e : m = n k by exact e ▸ hm θ hθ
  induction k using Fin.lastCases with
  | last =>
    have hoff : ∀ j, F.middleSystem hε hε' (Fin.last t) (Circle.exp (middleAngle ε)) ∉
        range (F.meridianSystem j) := fun j hj => by
      rw [F.middleSystem_last_middleAngle hε hε'] at hj
      refine F.squeezedTorus_notMem_of_lines hε hε' hε2 hr (A := {1})
        (mem_bands_of_coord (Or.inl rfl)) (fun a ha m => ?_)
        (mem_iUnion₂.2 ⟨1, rfl, mem_iUnion.2 ⟨j, hj⟩⟩)
      rw [mem_singleton_iff.1 ha]
      exact ne_add_intCast_of_mem_Ioo 0 (by norm_num [auxAlong, auxAcross, auxOffset]) m
    have hsub := F.sub_eq_of_hasJump_middle hε hε' hε2 hr hconst hCc
      (union_subset (subset_biUnion_of_mem (u := fun a => circleSet (F.auxFamilies hε hε' a))
          (x := 1) (by simp))
        (subset_biUnion_of_mem (u := fun a => circleSet (F.auxFamilies hε hε' a)) (x := 2)
          (by simp))) (hm _ hoff)
    have hz : ∀ j, f (F.labelPoint ε j) = 0 := fun j => hout _ fun i x hx =>
      F.band_ne_squeezedTorus i hx (squeezePair_mem_cross hε (by linarith)
        (mem_bands_of_coord (Or.inl (by fin_cases j <;> rfl))))
    rw [hn, ← hsub, hz, hz, sub_zero]
  | cast i =>
    have hmid : ∀ φ, F.middleSystem hε hε' i.castSucc (Circle.exp φ) =
        F.band i (φ, ε * Real.sin φ) := fun φ => by
      simp only [middleSystem, Fin.snoc_castSucc, graphCircle]
      exact circleDescent_exp ((F.isBand i).periodic_graph fun s => by simp) φ
    have hg : ∀ φ, auxGraphs ε 1 φ = 0 ∧ auxGraphs ε 2 φ = ε * Real.sin φ := fun φ => ⟨rfl, rfl⟩
    have hoff : ∀ j, F.middleSystem hε hε' i.castSucc (Circle.exp (π / 2)) ∉
        range (F.meridianSystem j) := fun j hj => by
      rw [hmid, Real.sin_pi_div_two, mul_one] at hj
      have := (F.band_mem_auxFamilies_iff hε hε' (by linarith) hr i
        (by rw [abs_of_pos hε]; linarith) 1).1 (mem_iUnion.2 ⟨j, hj⟩)
      rw [(hg _).1] at this
      exact hε.ne' this
    have hne : ∀ y : ℝ, |y| < 1 → y ≠ 0 → y ≠ ε → F.band i (π / 2, y) ∉ C := by
      intro y hy h0 h1 hy'
      rcases hy' with hy' | hy'
      · exact h0 ((F.band_mem_auxFamilies_iff hε hε' (by linarith) hr i hy 1).1 hy' |>.trans
          (hg _).1)
      · have := (F.band_mem_auxFamilies_iff hε hε' (by linarith) hr i hy 2).1 hy'
        rw [(hg _).2, Real.sin_pi_div_two, mul_one] at this
        exact h1 this
    have hKc : IsClosed (circleSet F.meridianSystem ∪
        ⋃ k ∈ {k | k ≠ i.castSucc}, range (F.middleSystem hε hε' k)) :=
      (isClosed_iUnion_of_finite hca).union
        ((Set.toFinite _).isClosed_biUnion fun k _ => hcb k)
    have hpt : F.middleSystem hε hε' i.castSucc (Circle.exp (π / 2)) ∉ circleSet F.meridianSystem ∪
        ⋃ k ∈ {k | k ≠ i.castSucc}, range (F.middleSystem hε hε' k) := by
      rintro (e | e)
      · exact (mem_iUnion.1 e).elim hoff
      · obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 e
        exact disjoint_left.1 (hb.disjoint hk) hkm (mem_range_self (f := F.auxFamilies hε hε' 2
          i.castSucc) _)
    have hloc : ∀ᶠ y in 𝓝 (F.middleSystem hε hε' i.castSucc (Circle.exp (π / 2))),
        y ∈ C → y ∈ range (F.middleSystem hε hε' i.castSucc) := by
      filter_upwards [hKc.isOpen_compl.mem_nhds hpt] with y hy hyC
      rcases hyC with hyC | hyC
      · exact absurd (Or.inl hyC) hy
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hyC
        obtain rfl : k = i.castSucc := by_contra fun hk' =>
          hy (Or.inr (mem_iUnion₂.2 ⟨k, hk', hk⟩))
        exact hk
    have key := Plus.sub_eq_of_hasJump_coords (P := F.band i) hCc hconst
      (hb.injective i.castSucc) (hb.contMDiff _) (hb.velocity_ne_zero _) (hm _ hoff) hloc
      (γ := fun φ => (φ, ε * Real.sin φ))
      ((hasDerivAt_id' (π / 2)).prodMk ((Real.hasDerivAt_sin _).const_mul ε)) hmid
      ((F.isBand i).contMDiff.mdifferentiableAt (by simp))
      (F.band_pos i _ (by simp [abs_of_pos hε]; linarith)) (e := (0, 1)) (τ := ε / 2)
      (by simp) (half_pos hε) (((F.isBand i).contMDiff.continuous.comp (by fun_prop)).continuousOn)
      (fun r hr1 hr0 => by
        simpa using hne (ε + r) (abs_lt.2 ⟨by linarith [hr1.1], by linarith [hr1.2]⟩)
          (by linarith [hr1.1]) (by simpa using hr0))
    have hy : ∀ r : ℝ, |r| ≤ ε / 2 → |ε + r| < 1 := fun r hr1 => by
      obtain ⟨h1, h2⟩ := abs_le.1 hr1
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    simp only [Real.sin_pi_div_two, mul_one, Prod.smul_mk, smul_eq_mul, mul_zero,
      Prod.mk_add_mk, add_zero] at key
    rw [hband i _ _ (hy _ (by rw [abs_of_pos (half_pos hε)])),
      hband i _ _ (hy _ (by rw [abs_neg, abs_of_pos (half_pos hε)])),
      Real.sin_pi_div_two, mul_one, if_neg (fun e => by linarith [e.2]),
      if_neg (fun e => by linarith [e.2]), if_pos ⟨by linarith, by linarith⟩] at key
    rw [← key, zero_sub, neg_neg]

end IsSmall

end FloerAnalysis.Surgery.TriangleFrame

end
