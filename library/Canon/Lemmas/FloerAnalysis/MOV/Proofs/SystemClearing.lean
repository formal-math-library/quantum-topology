/-
A system and small circles slid off a segment between two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.BP.Proofs.SystemSegment
import Canon.Lemmas.FloerAnalysis.BP.SlideClearing
import Canon.Lemmas.FloerAnalysis.INV.BandPants
import Canon.Lemmas.FloerAnalysis.INV.Proofs.AddRound
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition

/-!
# Slides off a segment between two basepoints

A segment off a system `T` joins the last basepoint to the first and meets no other one.  Another
system with small circles about the basepoints after the first is moved in general position, and
the small circle about the last basepoint clears the segment of all circles.  The segment is then
in one piece off `T` and every non-separating subfamily of the new circles.

This is bookkeeping of the proof that systems bounding discs are joined; no knot enters.

## Main results

* `FloerAnalysis.MOV.exists_line_disc`: a parametrised plane about such a segment.
* `FloerAnalysis.MOV.exists_steps_clearing`: the slides.
-/

open Set Function Metric Topology Relation
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace FloerAnalysis.MOV

open INV (IsPointedFamily IsFamilyStep IsRounds withRounds)

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ}

/-- **A plane about a segment.**  Two points off a system of circles are the ends of a segment in
a parametrised plane off the circles, and the segment misses any finitely many other points. -/
theorem exists_line_disc (hS : Surface.IsOfType S g 0 0) (hg : 0 < g) {avoid : Set S}
    {T : Fin g → Circle → S} (hT : IsSystem avoid T) {a b : S} (ha : a ∉ ⋃ i, range (T i))
    (hb : b ∉ ⋃ i, range (T i)) (hab : b ≠ a) {E : Set S} (hE : E.Finite) :
    ∃ Φ : ℂ → S, BP.IsDisc Φ univ ∧ Φ (-1) = b ∧ Φ 1 = a ∧ (∀ z, Φ z ∉ ⋃ i, range (T i)) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, Φ x ∈ E → x = -1 ∨ x = 1 := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨τ, hτ, hτi, hτT, hτb, hτa⟩ := BP.exists_segment_of_system hS hg hT hb ha hab
  set L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hLreal : ∀ x : ℝ, L (x : ℂ) = !₂[x, 0] := fun x => by
    ext i
    fin_cases i <;> simp [L, Complex.orthonormalBasisOneI_repr_apply]
  set Q : ℂ → S := τ ∘ L
  have hQd : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z) := fun z => by
    have h := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ, ℂ)) (g := τ) (f := ⇑L) z
      (hτ.contMDiff.mdifferentiable (by simp) _) ((L.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _)
    rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q z = _ from h]
    intro u v huv
    have h1 := ((hτ (L z)).mfderivToContinuousLinearEquiv (by simp)).injective (show _ = _ from huv)
    rw [mfderiv_eq_fderiv, L.fderiv] at h1
    exact L.injective h1
  obtain ⟨κ, hκ, hD⟩ := INV.exists_isDisc_of_immersion (Q := Q) isOpen_univ isPreconnected_univ
    (fun z _ => mem_univ _) (hτ.contMDiff.comp L.contDiff.contMDiff).contMDiffOn
    (hτi.comp L.injective).injOn fun z _ => hQd z
  have hκr : ∀ x : ℝ, κ x = x := fun x => by
    rcases hκ with rfl | rfl <;> simp
  set P : Set ℂ := (Q ∘ κ) ⁻¹' E
  have hP : P.Finite := hE.preimage ((injOn_univ).1 hD.injOn).injOn
  -- a parabola off the points
  obtain ⟨c, hc⟩ := (hP.image fun p : ℂ => p.im / (1 - p.re ^ 2)).infinite_compl.nonempty
  set ρ : ℝ → ℝ := fun x => 1 - x ^ 2
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub (contDiff_id.pow 2)
  have hend : ∀ x : ℝ, x ^ 2 = 1 → BP.shear ρ c (x : ℂ) = (x : ℂ) := fun x hx => by
    simp [BP.shear, ρ, hx]
  refine ⟨(Q ∘ κ) ∘ BP.shear ρ c, by simpa using hD.comp_shear c hρ, ?_, ?_, fun z => hτT _,
    fun x hx hxE => ?_⟩
  · have := hend (-1) (by norm_num)
    rw [Complex.ofReal_neg, Complex.ofReal_one] at this
    rw [comp_apply, this, comp_apply, ← Complex.ofReal_one, ← Complex.ofReal_neg, hκr]
    exact (congrArg τ (hLreal _)).trans hτb
  · have := hend 1 (by norm_num)
    rw [Complex.ofReal_one] at this
    rw [comp_apply, this, comp_apply, ← Complex.ofReal_one, hκr]
    exact (congrArg τ (hLreal _)).trans hτa
  · refine (eq_endpoints_or_mem_Ioo_of_mem_Icc hx).imp id fun h => h.resolve_right fun h => ?_
    refine hc ⟨BP.shear ρ c x, hxE, ?_⟩
    have hne : (1 : ℝ) - x ^ 2 ≠ 0 := by nlinarith [h.1, h.2]
    simp [BP.shear_re, BP.shear_im, ρ, hne]

variable {m : ℕ} {w : Fin (m + 2) → S}

/-- **Slides off a segment.**  Of two systems, the second with small circles about the basepoints
after the first is carried by isotopies and handleslides off the basepoints to a family such that
a connected set holds the last basepoint and the first, no other one, and misses the first system
and every non-separating subfamily of the family. -/
theorem exists_steps_clearing (hS : Surface.IsOfType S g 0 0) (hg : 0 < g) (hw : Injective w)
    {T T' : Fin g → Circle → S} (hT : IsSystem (range w) T) (hT' : IsSystem (range w) T') :
    ∃ (ψ : Fin (m + 1) → ℂ → S) (F : Fin (g + (m + 1)) → Circle → S) (C : Set S),
      IsRounds w (⋃ i, range (T' i)) ψ ∧ IsPointedFamily w F ∧
      ReflTransGen (IsFamilyStep w) (withRounds T' ψ) F ∧ IsClosed C ∧ IsPreconnected C ∧
      w (Fin.last (m + 1)) ∈ C ∧ w 0 ∈ C ∧ Disjoint C (⋃ i, range (T i)) ∧
      C ∩ range w ⊆ {w (Fin.last (m + 1)), w 0} ∧
      ∀ T₁ : Fin g → Circle → S, (∀ i, ∃ l, range (T₁ i) = range (F l)) →
        IsPreconnected (⋃ i, range (T₁ i))ᶜ → Disjoint C (⋃ i, range (T₁ i)) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hwT : ∀ {T : Fin g → Circle → S}, IsSystem (range w) T → ∀ n, w n ∉ ⋃ i, range (T i) :=
    fun {T} hT n h => let ⟨i, hi⟩ := mem_iUnion.1 h
      disjoint_left.1 (hT.disjoint_avoid i) hi (mem_range_self n)
  have hclosed : ∀ {T : Fin g → Circle → S}, IsSystem (range w) T →
      IsClosed (⋃ i, range (T i)) := fun {T} hT =>
    isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hT.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  set a := w 0 with ha
  set b := w (Fin.last (m + 1)) with hb
  have hab : b ≠ a := hw.ne (Fin.last_pos).ne'
  obtain ⟨Φ, hΦ, hΦb, hΦa, hΦT, hΦE⟩ :=
    exists_line_disc hS hg hT (hwT hT 0) (hwT hT (Fin.last (m + 1))) hab (finite_range w)
  have hΦc : Continuous Φ := continuousOn_univ.1 hΦ.contMDiffOn.continuousOn
  have hΦi : Injective Φ := injOn_univ.1 hΦ.injOn
  set seg : Set S := (fun x : ℝ => Φ x) '' Icc (-1 : ℝ) 1
  have hseg : IsClosed seg :=
    (isCompact_Icc.image (hΦc.comp Complex.continuous_ofReal)).isClosed
  -- the disc about the last basepoint
  set Γ₀ : Set S := (⋃ i, range (T i)) ∪ ⋃ i, range (T' i)
  have hΓ₀ : IsClosed Γ₀ := (hclosed hT).union (hclosed hT')
  set K₀ : Set S := Γ₀ ∪ w '' {Fin.last (m + 1)}ᶜ
  have hK₀ : IsClosed K₀ := hΓ₀.union ((toFinite _).image w).isClosed
  have hbK₀ : b ∉ K₀ := by
    rintro (h | ⟨n, hn, hnb⟩)
    · exact h.elim (hwT hT _) (hwT hT' _)
    · exact hn (hw hnb)
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1 (hΦc.continuousAt.preimage_mem_nhds
    (hK₀.isOpen_compl.mem_nhds (hΦb.symm ▸ hbK₀ : Φ (-1) ∈ K₀ᶜ)))
  set ρ : ℝ := min (δ / 3) (1 / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ 1 / 4 := min_le_right _ _
  set χb : ℂ → S := fun z => Φ (-1 + ρ • z)
  have hχb : BP.IsDisc χb univ := by
    simpa [χb, Complex.real_smul] using HS.isDisc_comp_affine hΦ (-1) hρ
  have hχbK : Disjoint (χb '' closedBall (0 : ℂ) 2) K₀ := disjoint_left.2 fun x ⟨z, hz, hzx⟩ => by
    subst hzx
    refine fun hx => hδK (a := -1 + ρ • z) ?_ hx
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    have : ρ * ‖z‖ ≤ δ / 3 * 2 :=
      mul_le_mul (min_le_left _ _) (by simpa using hz) (norm_nonneg z) (by positivity)
    linarith
  have hχb0 : χb 0 = b := by simpa [χb] using hΦb
  -- the discs about the others
  set w₁ : Fin (m + 1) → S := fun i => w i.castSucc
  set Γ₁ : Set S := Γ₀ ∪ seg ∪ χb '' closedBall (0 : ℂ) 2
  have hsub1 : ∀ j : Fin m, j.succ.castSucc ≠ Fin.last (m + 1) ∧ j.succ.castSucc ≠ 0 := fun j =>
    ⟨(Fin.castSucc_lt_last _).ne, by simp⟩
  obtain ⟨ψ₁, hψ₁⟩ := INV.exists_isRounds (w := w₁) (hw.comp (Fin.castSucc_injective _))
    (Γ := Γ₁) ((hΓ₀.union hseg).union ((isCompact_closedBall 0 2).image_of_continuousOn
      (hχb.contMDiffOn.continuousOn.mono (subset_univ _))).isClosed) (fun j => by
    rintro ((h | ⟨x, hx, hxw⟩) | h)
    · exact h.elim (hwT hT _) (hwT hT' _)
    · rcases hΦE x hx ⟨_, hxw.symm⟩ with rfl | rfl
      · exact (hsub1 j).1 (hw (hxw.symm.trans (by simpa using hΦb)))
      · exact (hsub1 j).2 (hw (hxw.symm.trans (by simpa using hΦa)))
    · exact disjoint_left.1 hχbK h (Or.inr (mem_image_of_mem w (hsub1 j).1)))
  have hψ₁seg : ∀ j, Disjoint (ψ₁ j '' closedBall (0 : ℂ) 2) seg := fun j =>
    (hψ₁.disjoint_insert j).mono_right ((subset_union_right.trans subset_union_left).trans
      (subset_insert _ _))
  set ψ : Fin (m + 1) → ℂ → S := Fin.snoc ψ₁ χb
  have hψ : IsRounds w Γ₀ ψ := (hψ₁.mono (subset_union_left.trans subset_union_left)).snoc hχb
    (subset_univ _) hχb0 (disjoint_union_right.2 ⟨hχbK.mono_right (insert_subset
      (Or.inr (mem_image_of_mem w (Fin.last_pos).ne)) subset_union_left),
      disjoint_iUnion_right.2 fun j => ((hψ₁.disjoint_insert j).mono_right
        (subset_union_right.trans (subset_insert _ _))).symm⟩)
  -- the second system in general position
  set cQ : Circle → S := fun u => Φ ((2 * (u : ℂ).re : ℝ) : ℂ)
  have hcQ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ cQ :=
    (contMDiffOn_univ.1 hΦ.contMDiffOn).comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.reCLM.contDiff)).contMDiff.comp
        (contMDiff_coe_sphere (E := ℂ) (n := 1)))
  set K : Set S := range w ∪ ⋃ j, ψ j '' closedBall (0 : ℂ) 2
  have hK : IsClosed K := (finite_range w).isClosed.union (isClosed_iUnion_of_finite fun j => by
    obtain ⟨O, hd, hO⟩ := hψ.exists_isDisc j
    exact ((isCompact_closedBall 0 2).image_of_continuousOn
      (hd.contMDiffOn.continuousOn.mono hO)).isClosed)
  have hT'K : ∀ i, Disjoint (range (T' i)) K := fun i => disjoint_union_right.2
    ⟨hT'.disjoint_avoid i, disjoint_iUnion_right.2 fun j => ((hψ.disjoint_insert j).mono_right
      (((subset_iUnion (fun i => range (T' i)) i).trans subset_union_right).trans
        (subset_insert _ _))).symm⟩
  obtain ⟨T₂, e, hT₂e, hT₂d, hT₂K, hiso, htr, -, -, -, he1⟩ :=
    exists_transverse_translate hT'.isSmoothEmbedding hT'.disjoint hK hT'K
      (b := (Fin.cons cQ T : Fin (g + 1) → Circle → S))
      (Fin.cases hcQ fun i => (hT.isSmoothEmbedding i).contMDiff)
  have hT₂ : IsSystem (range w) T₂ := ⟨hT₂e, hT₂d, fun i => (hT₂K i).mono_right subset_union_left,
    by
      rw [show (⋃ i, range (T₂ i)) = e 1 '' ⋃ i, range (T' i) by simp only [image_iUnion, he1],
        ← (e 1).image_compl]
      exact hT'.isPreconnected_compl.image _ (e 1).continuous.continuousOn⟩
  have hψ₂ : IsRounds w (⋃ i, range (T₂ i)) ψ :=
    ⟨hψ.exists_isDisc, hψ.apply_zero, hψ.disjoint, fun j => by
      rw [insert_eq, disjoint_union_right]
      exact ⟨(hψ.disjoint_insert j).mono_right (singleton_subset_iff.2 (mem_insert _ _)),
        disjoint_iUnion_right.2 fun i => ((hT₂K i).mono_right ((subset_iUnion
          (fun j => ψ j '' closedBall (0 : ℂ) 2) j).trans subset_union_right)).symm⟩⟩
  have hψ' : IsRounds w (⋃ i, range (T' i)) ψ := hψ.mono subset_union_right
  have hstep : IsFamilyStep w (withRounds T' ψ) (withRounds T₂ ψ) :=
    ⟨hψ'.isPointedFamily hw hT', hψ₂.isPointedFamily hw hT₂,
      Or.inl (INV.isSmoothCircleIsotopy_withRounds hiso hψ' (hψ'.isPointedFamily hw hT'))⟩
  -- the upper circles
  have hex : ∀ j, ∃ χ O, BP.IsDisc χ O ∧ closedBall (0 : ℂ) 2 ⊆ O ∧ χ 0 = w j.succ ∧
      χ '' closedBall (0 : ℂ) 2 ⊆ ψ j '' ball (0 : ℂ) 1 := fun j => by
    obtain ⟨O, hd, hO⟩ := hψ.exists_isDisc j
    exact BP.exists_disc_within _ ((hd.isOpen_image isOpen_ball
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)).trans hO)).mem_nhds
      ⟨0, mem_ball_self one_pos, hψ.apply_zero j⟩)
  choose χ Oχ hχ hOχ hχ0 hχsub using hex
  have hχ2 : ∀ j, χ j '' closedBall (0 : ℂ) 2 ⊆ ψ j '' closedBall (0 : ℂ) 2 := fun j =>
    (hχsub j).trans (image_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall one_le_two)))
  have hχr : IsRounds w (⋃ i, range (T i)) χ :=
    ⟨fun j => ⟨Oχ j, hχ j, hOχ j⟩, hχ0, fun i j hij => (hψ.disjoint hij).mono (hχ2 i) (hχ2 j),
      fun j => ((hψ.mono subset_union_left).disjoint_insert j).mono_left (hχ2 j)⟩
  have hψoff : ∀ (l : Fin g) (j : Fin (m + 1)),
      Disjoint (range (T l)) (range (BP.discCircle (ψ j) 0)) := fun l j =>
    ((hψ.disjoint_insert j).mono (INV.range_discCircle_subset j)
      (((subset_iUnion (fun i => range (T i)) l).trans subset_union_left).trans
        (subset_insert _ _))).symm
  have hψχ : ∀ i j, Disjoint (range (BP.discCircle (ψ i) 0)) (range (BP.discCircle (χ j) 0)) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨O, hd, hO⟩ := hψ.exists_isDisc i
      rw [BP.range_discCircle]
      refine disjoint_left.2 fun x ⟨z, hz, hzx⟩ hx => ?_
      obtain ⟨y, hy, hyx⟩ := hχsub i (INV.range_discCircle_subset i hx)
      have h12 : closedBall (0 : ℂ) 1 ⊆ O :=
        (closedBall_subset_closedBall one_le_two).trans hO
      obtain rfl := hd.injOn (h12 (sphere_subset_closedBall hz))
        (h12 (ball_subset_closedBall hy)) (hzx.trans hyx.symm)
      exact (mem_ball.1 hy).ne (mem_sphere.1 hz)
    · exact (hψ.disjoint hij).mono (INV.range_discCircle_subset i)
        ((INV.range_discCircle_subset j).trans (hχ2 j))
  have hcross : ∀ i l s t, withRounds T₂ ψ i s = withRounds T χ l t →
      (conj (HeegaardFloer.velocity (withRounds T₂ ψ i) s) *
        HeegaardFloer.velocity (withRounds T χ l) t).im ≠ 0 := by
    intro i l s t h
    induction i using Fin.addCases with
    | left i =>
      induction l using Fin.addCases with
      | left l =>
        simp only [withRounds, Fin.append_left] at h ⊢
        simpa using htr i l.succ s t (by simpa using h)
      | right l =>
        simp only [withRounds, Fin.append_left, Fin.append_right] at h
        exact absurd (Or.inr (mem_iUnion.2 ⟨l, hχ2 l (INV.range_discCircle_subset l ⟨t, h.symm⟩)⟩))
          (disjoint_left.1 (hT₂K i) (mem_range_self s))
    | right i =>
      induction l using Fin.addCases with
      | left l =>
        simp only [withRounds, Fin.append_left, Fin.append_right] at h
        exact absurd ⟨s, h⟩ (disjoint_left.1 (hψoff l i) (mem_range_self t))
      | right l =>
        simp only [withRounds, Fin.append_right] at h
        exact absurd ⟨t, h.symm⟩ (disjoint_left.1 (hψχ i l) (mem_range_self s))
  have hlow := hψ₂.isPointedFamily hw hT₂
  have hup := hχr.isPointedFamily hw hT
  let D : PointedDiagram :=
    { genus := g
      k := m + 2
      d := g + (m + 1)
      d_add_one := by omega
      d_pos := by omega
      Surface := S
      nonemptySurface := ⟨w 0⟩
      isOfType := hS
      lower := withRounds T₂ ψ
      upper := withRounds T χ
      w := w
      lower_isSmoothEmbedding := hlow.isSmoothEmbedding
      upper_isSmoothEmbedding := hup.isSmoothEmbedding
      lower_disjoint := hlow.disjoint
      upper_disjoint := hup.disjoint
      transverse := hcross
      w_injective := hw
      w_notMem := fun n h => h.elim (hlow.notMem n) (hup.notMem n)
      lower_component := hlow.component
      upper_component := hup.component }
  -- the arc
  set i₀ : Fin (g + (m + 1)) := Fin.natAdd g (Fin.last m)
  have hround : ∀ T₀ : Fin g → Circle → S, withRounds T₀ ψ i₀ = BP.discCircle χb 0 := fun T₀ => by
    simp only [withRounds, i₀, Fin.append_right, ψ, Fin.snoc_last]
  set x : ℝ → ℝ := fun t => -1 + ρ + t * (2 - ρ)
  set a' : ℝ := -ρ / (2 - ρ)
  set η : ℝ → D.Surface := fun t => Φ (x t)
  have h2 : 0 < 2 - ρ := by linarith
  have ha' : a' * (2 - ρ) = -ρ := div_mul_cancel₀ _ h2.ne'
  have ha'0 : a' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
  have hxi : Injective x := fun s t h => mul_right_cancel₀ h2.ne' (add_left_cancel h)
  have hxI : ∀ t ∈ Icc a' 1, x t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    constructor <;> simp only [x] <;> nlinarith [ht.1, ht.2]
  have hηi : Injective η := hΦi.comp (Complex.ofReal_injective.comp hxi)
  have hg' : ∀ t, HasDerivAt (fun t => ((x t : ℝ) : ℂ)) ((2 - ρ : ℝ) : ℂ) t := fun t => by
    simpa [x] using (((hasDerivAt_id t).mul_const (2 - ρ)).const_add (-1 + ρ)).ofReal_comp
  have hvel : ∀ t, curveVelocity η t =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (x t : ℂ) : ℂ →L[ℝ] ℂ) ((2 - ρ : ℝ) : ℂ) := fun t =>
    BP.curveVelocity_comp (g := fun t => ((x t : ℝ) : ℂ))
      (hΦ.mdifferentiableAt (mem_univ _)) (hg' t)
  -- what the arc meets
  have hsegη : ∀ t ∈ Icc a' 1, η t ∈ seg := fun t ht => ⟨x t, hxI t ht, rfl⟩
  have hχb' : ∀ t ∈ Icc a' 1, ∀ z : ℂ, ‖z‖ ≤ 1 → η t = χb z → t ≤ 0 ∧ (t = 0 → z = 1) := by
    intro t _ z hz h
    have h1 : ((x t : ℝ) : ℂ) = -1 + ρ • z := hΦi h
    have hre := congrArg Complex.re h1
    simp [x] at hre
    have hzr := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).2
    refine ⟨by nlinarith, fun ht => smul_right_injective ℂ hρ.ne' (add_left_cancel (h1.symm.trans ?_))⟩
    simp [x, ht]
  have hη0 : η 0 = BP.discCircle χb 0 1 := by simp [η, χb, x, BP.discCircle]
  have hclear : ∀ t ∈ Icc a' 1, ∀ j, η t ∉ χ j '' closedBall (0 : ℂ) 2 ∨ t < 0 := by
    intro t ht j
    induction j using Fin.lastCases with
    | last =>
      by_cases ht0 : t < 0
      · exact Or.inr ht0
      refine Or.inl fun h => ?_
      obtain ⟨z, hz, hzη⟩ := hχsub _ h
      simp only [ψ, Fin.snoc_last] at hzη
      obtain ⟨ht1, hz1⟩ := hχb' t ht z (mem_closedBall_zero_iff.1 (ball_subset_closedBall hz))
        hzη.symm
      rw [hz1 (le_antisymm ht1 (not_lt.1 ht0))] at hz
      simp at hz
    | cast j =>
      refine Or.inl fun h => disjoint_left.1 (hψ₁seg j) ?_ (hsegη t ht)
      simpa [ψ] using hχ2 _ h
  have hlowη : ∀ t ∈ Icc a' 1, ∀ j : Fin (m + 1), η t ∈ range (BP.discCircle (ψ j) 0) →
      j = Fin.last m ∧ t ≤ 0 := by
    intro t ht j h
    induction j using Fin.lastCases with
    | last =>
      refine ⟨rfl, ?_⟩
      rw [BP.range_discCircle] at h
      obtain ⟨z, hz, hzη⟩ := h
      simp only [ψ, Fin.snoc_last] at hzη
      exact (hχb' t ht z (mem_sphere_zero_iff_norm.1 hz).le hzη.symm).1
    | cast j =>
      refine absurd (hsegη t ht) (disjoint_left.1 (hψ₁seg j) ?_)
      simpa [ψ] using INV.range_discCircle_subset _ h
  have hwη : ∀ t ∈ Icc a' 1, η t ∈ range w → t = a' ∨ t = 1 := fun t ht h => by
    rcases hΦE (x t) (hxI t ht) h with h | h
    · refine Or.inl (hxi ?_)
      rw [h]
      simp [x, ha']
    · refine Or.inr (hxi ?_)
      rw [h]
      simp [x]
      ring
  have hbK : Disjoint (χb '' closedBall (0 : ℂ) 2) (⋃ i, range (T₂ i)) :=
    disjoint_iUnion_right.2 fun i => ((hT₂K i).mono_right (fun x hx => Or.inr
      (mem_iUnion.2 ⟨Fin.last m, by simpa [ψ] using hx⟩))).symm
  have harc : BP.IsClearingArc D (∅ : Set D.Surface) i₀ η :=
    { contMDiff := (contMDiffOn_univ.1 hΦ.contMDiffOn).comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
          (contDiff_id.mul contDiff_const))).contMDiff)
      injOn := hηi.injOn
      velocity_ne := fun t _ h0 => by
        rw [hvel t] at h0
        have := (BP.bijective_of_det_ne_zero (hΦ.det_pos _ (mem_univ _)).ne').1
          (h0.trans (map_zero _).symm)
        exact h2.ne' (Complex.ofReal_eq_zero.1 this)
      start := by
        show η 0 ∈ range (withRounds T₂ ψ i₀)
        rw [hround T₂, hη0]
        exact mem_range_self _
      only_start := fun t ht h => by
        rw [show D.lower i₀ = BP.discCircle χb 0 from hround T₂] at h
        have := (hlowη t ⟨ha'0.trans ht.1.le, ht.2⟩ (Fin.last m) (by simpa [ψ] using h)).2
        linarith [ht.1]
      end_notMem := fun h => hlow.notMem 0 (by
        have h' : Φ (x 1 : ℂ) ∈ ⋃ l, range (withRounds T₂ ψ l) := h
        rwa [show x 1 = 1 by simp [x]; ring, Complex.ofReal_one, hΦa] at h')
      upper_notMem := fun t ht h => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        induction l using Fin.addCases with
        | left l =>
          exact hΦT _ (mem_iUnion.2 ⟨l, by simpa [D, withRounds] using hl⟩)
        | right l =>
          rcases hclear t ⟨ha'0.trans ht.1, ht.2⟩ l with h' | h'
          · exact h' (INV.range_discCircle_subset l (by simpa [D, withRounds] using hl))
          · linarith [ht.1]
      marked_notMem := fun t ht h => by
        rcases hwη t ⟨ha'0.trans ht.1, ht.2.le⟩ (h.resolve_right (notMem_empty _)) with rfl | rfl
        · have : a' < 0 := div_neg_of_neg_of_pos (by linarith) h2
          linarith [ht.1]
        · exact ht.2.false
      transverse := fun l s t ht hst => by
        rw [hvel t]
        induction l using Fin.addCases with
        | left l =>
          have hst' : T₂ l s = Φ (x t : ℂ) := by simpa [D, withRounds, η] using hst
          have hxt := hxI t ⟨ha'0.trans ht.1, ht.2⟩
          set u : Circle := Circle.exp (Real.arccos (x t / 2))
          have hu : 2 * (u : ℂ).re = x t := by
            simp [u, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
              Real.cos_arccos (x := x t / 2) (by linarith [hxt.1]) (by linarith [hxt.2])]
            ring
          have hmain := htr l 0 s u (by simp only [Fin.cons_zero, cQ, hu]; exact hst')
          have hσ : ∀ θ : ℝ, HasDerivAt
              (fun θ : ℝ => ((2 * ((u * Circle.exp θ : Circle) : ℂ).re : ℝ) : ℂ))
              ((deriv (fun θ : ℝ => 2 * ((u * Circle.exp θ : Circle) : ℂ).re) θ : ℝ) : ℂ) θ :=
            fun θ => (((contDiff_const.mul (Complex.reCLM.contDiff.comp (contDiff_const.mul
              (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp
                contMDiff_circleExp))))).differentiable (n := ∞) (by simp)) θ).hasDerivAt.ofReal_comp
          have hv := hΦ.velocity_eq (c := cQ) (s := u) (mem_univ _) (hσ 0)
            (Filter.Eventually.of_forall fun θ => by simp [cQ])
          simp only [Fin.cons_zero] at hmain
          rw [hv, Circle.exp_zero, mul_one, hu] at hmain
          intro h0
          refine hmain ?_
          refine (BP.signedArea_eq_im _ _).symm.trans ?_
          set v : ℝ := deriv (fun θ : ℝ => 2 * ((u * Circle.exp θ : Circle) : ℂ).re) 0
          set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (x t : ℂ)
          have hl : D.lower (Fin.castAdd (m + 1) l) = T₂ l := by simp [D, withRounds]
          rw [hl] at h0
          have hlin : ((v : ℝ) : ℂ) = (v / (2 - ρ)) • ((2 - ρ : ℝ) : ℂ) := by
            rw [Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ h2.ne']
          refine (congrArg (signedArea _) ((congrArg L hlin).trans (map_smul L _ _))).trans ?_
          exact (BP.signedArea_smul_snd _ _ _).trans (by rw [show signedArea _ (L _) = 0 from h0,
            mul_zero])
        | right l =>
          have hmem : η t ∈ range (BP.discCircle (ψ l) 0) :=
            ⟨s, by simpa [D, withRounds] using hst⟩
          obtain ⟨rfl, ht0⟩ := hlowη t ⟨ha'0.trans ht.1, ht.2⟩ l hmem
          obtain rfl : t = 0 := le_antisymm ht0 ht.1
          have hD' : D.lower (Fin.natAdd g (Fin.last m)) = BP.discCircle χb 0 := hround T₂
          rw [hD'] at hst ⊢
          obtain rfl : s = 1 := ((hχb.isSmoothEmbedding_discCircle (c := 0)
            (subset_univ _)).isEmbedding.injective) (hst.trans hη0)
          have hσ : HasDerivAt
              (fun θ : ℝ => -1 + ρ • ((1 * Circle.exp θ : Circle) : ℂ)) (ρ • Complex.I) 0 := by
            have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (θ * Complex.I)) Complex.I 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
            simpa [Circle.coe_exp] using (h1.const_smul ρ).const_add (-1)
          have hv := hΦ.velocity_eq (c := BP.discCircle χb 0) (s := 1) (mem_univ _) hσ
            (Filter.Eventually.of_forall fun θ => by simp [BP.discCircle, χb])
          rw [hv, show -1 + ρ • ((1 * Circle.exp 0 : Circle) : ℂ) = ((x 0 : ℝ) : ℂ) by simp [x],
            ]
          refine ne_of_eq_of_ne (BP.signedArea_map_eq _ _ _) ?_
          refine mul_ne_zero (hΦ.det_pos _ (mem_univ _)).ne' ?_
          simp [signedArea, hρ.ne', h2.ne'] }
  have hback : ∀ t ∈ Ico a' 0, η t ∉ ⋃ l, range (D.lower l) := fun t ht h => by
    have hball : η t ∈ χb '' ball (0 : ℂ) 1 := by
      have hz : ((x t : ℝ) : ℂ) = -1 + ρ • (((x t + 1) / ρ : ℝ) : ℂ) := by
        rw [Complex.real_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hρ.ne']
        push_cast
        ring
      refine ⟨(((x t + 1) / ρ : ℝ) : ℂ), ?_, congrArg Φ hz.symm⟩
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt, lt_div_iff₀ hρ,
        div_lt_one hρ]
      constructor <;> simp only [x] <;> nlinarith [ht.1, ht.2]
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    induction l using Fin.addCases with
    | left l =>
      exact disjoint_left.1 hbK
        (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)) hball)
        (mem_iUnion.2 ⟨l, by simpa [D, withRounds] using hl⟩)
    | right l =>
      obtain ⟨rfl, -⟩ := hlowη t ⟨ht.1, ht.2.le.trans zero_le_one⟩ l
        (by simpa [D, withRounds] using hl)
      obtain ⟨z, hz, hzη⟩ := hball
      rw [show D.lower (Fin.natAdd g (Fin.last m)) = BP.discCircle χb 0 from hround T₂,
        BP.range_discCircle] at hl
      obtain ⟨y, hy, hyη⟩ := hl
      obtain rfl := hχb.injOn (mem_univ y) (mem_univ z) (hyη.trans hzη.symm)
      exact (mem_ball.1 hz).ne (mem_sphere.1 hy)
  obtain ⟨F, hF, hFi, -, -, hFback, hFclear, -, hslides, -⟩ :=
    BP.exists_slides_clearing isClosed_empty (empty_disjoint _) harc ha'0 hηi.injOn hback
  have hFp : ∀ {c : Fin (g + (m + 1)) → Circle → S}, BP.IsLowerFamily D c → IsPointedFamily w c :=
    fun hc => ⟨hc.isSmoothEmbedding, hc.disjoint, hc.w_notMem, hc.component⟩
  have hchain : ReflTransGen (IsFamilyStep w) (withRounds T₂ ψ) F := by
    have hlast : ∀ {c : Fin (g + (m + 1)) → Circle → S},
        ReflTransGen (fun c c' => BP.IsLowerFamily D c' ∧
          IsSmoothHandleslide (range D.w ∪ ∅) c c') D.lower c →
        IsPointedFamily w c ∧ ReflTransGen (IsFamilyStep w) D.lower c := fun h => by
      induction h with
      | refl => exact ⟨hlow, .refl⟩
      | tail _ hs ih =>
        exact ⟨hFp hs.1, ih.2.tail ⟨ih.1, hFp hs.1, Or.inr (by simpa using hs.2)⟩⟩
    exact (hlast hslides).2
  have hFi' : range (F i₀) = range (BP.discCircle χb 0) := by
    rw [hFi]
    exact congrArg range (hround T₂)
  refine ⟨ψ, F, seg, hψ', hFp hF, (ReflTransGen.single hstep).trans hchain, hseg,
    isPreconnected_Icc.image _ (hΦc.comp Complex.continuous_ofReal).continuousOn,
    ⟨-1, ⟨le_rfl, by norm_num⟩, by simpa using hΦb⟩, ⟨1, ⟨by norm_num, le_rfl⟩, by simpa using hΦa⟩,
    disjoint_left.2 fun y ⟨r, _, hr⟩ hy => hΦT _ (hr ▸ hy), ?_, fun T₁ hT₁ hconn => ?_⟩
  · rintro y ⟨⟨r, hr, rfl⟩, hy⟩
    rcases hΦE r hr hy with rfl | rfl
    · exact Or.inl (by simpa using hΦb)
    · exact Or.inr (by simpa using hΦa)
  have hwT₁ : ∀ n, w n ∉ ⋃ i, range (T₁ i) := fun n h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨l, hl⟩ := hT₁ i
    exact (hFp hF).notMem n (mem_iUnion.2 ⟨l, hl ▸ hi⟩)
  refine disjoint_left.2 fun y ⟨r, hr, hry⟩ hy => ?_
  subst hry
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Icc a' 1, x t = r := by
    refine ⟨(r + 1 - ρ) / (2 - ρ), ⟨?_, ?_⟩, by simp [x, h2.ne']⟩
    · exact div_le_div_of_nonneg_right (by linarith [hr.1]) h2.le
    · rw [div_le_one h2]
      linarith [hr.2]
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨l, hl⟩ := hT₁ i
  have hmem : η t ∈ range (F l) := hl ▸ hi
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · exact hFback t ⟨ht.1, ht0⟩ (mem_iUnion.2 ⟨l, hmem⟩)
  swap
  · exact hFclear t ⟨ht0, ht.2⟩ (mem_iUnion.2 ⟨l, hmem⟩)
  -- at the start of the arc only the small circle passes, and it separates
  obtain rfl : l = i₀ := by
    by_contra hne
    refine disjoint_left.1 ((hFp hF).disjoint hne) hmem (hFi'.symm.subset ?_)
    exact ⟨1, hη0.symm⟩
  have hsub : χb '' sphere (0 : ℂ) 1 ⊆ ⋃ i, range (T₁ i) := by
    rw [← BP.range_discCircle, ← hFi', ← hl]
    exact subset_iUnion (fun i => range (T₁ i)) i
  have hBo : IsOpen (χb '' ball (0 : ℂ) 1) := hχb.isOpen_image isOpen_ball (subset_univ _)
  have hDc : IsClosed (χb '' closedBall (0 : ℂ) 1) := ((isCompact_closedBall 0 1).image_of_continuousOn
    (hχb.contMDiffOn.continuousOn.mono (subset_univ _))).isClosed
  have hcover : (⋃ i, range (T₁ i))ᶜ ⊆ χb '' ball (0 : ℂ) 1 ∪ (χb '' closedBall (0 : ℂ) 1)ᶜ := by
    intro z hz
    refine (em (z ∈ χb '' closedBall (0 : ℂ) 1)).imp (fun h => ?_) id
    rw [← ball_union_sphere, image_union] at h
    exact h.resolve_right fun h => hz (hsub h)
  have haD : a ∉ χb '' closedBall (0 : ℂ) 1 := fun h => disjoint_left.1 hχbK
    (image_mono (closedBall_subset_closedBall one_le_two) h)
    (Or.inr (mem_image_of_mem w (Fin.last_pos).ne))
  have := hconn.subset_left_of_subset_union hBo hDc.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcover
    ⟨b, hwT₁ _, ⟨0, mem_ball_self one_pos, hχb0⟩⟩ (hwT₁ 0)
  exact haD (image_mono ball_subset_closedBall this)

end FloerAnalysis.MOV

end
