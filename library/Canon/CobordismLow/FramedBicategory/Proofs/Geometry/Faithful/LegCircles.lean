import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Capping
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.CircleDegree
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Induction
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StateFamily
import Canon.Other.Proofs.Lemmas.TQFT.Extended.BordismCurves

/-!
# The circles of a composite of standard circles

A connected closed framed 1-bordism is one loop, which can be run so that the upward vector is to
its left. In a composite of standard circles these loops follow each other in time, and the
velocity along the one of `circleTurn n` turns `n` times. So the surface of a framed 2-bordism from
such a composite to nothing has a capping whose ends have the degrees `n + 1`.

## Main definitions

* `CobordismLow.FramedBordism.LoopSystem`: positive loops around all circles of a bordism, with
  their turns.

## Main results

* `CobordismLow.FramedBordism.exists_isPositiveLoop`: a connected closed bordism is a positive loop.
* `CobordismLow.FramedModel.exists_loopSystem_composeList`: the loops of a composite of circles.
* `CobordismLow.FramedModel.exists_capping_composeList`: the degrees of its ends.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

namespace FramedBordism

/-- The curve of a closed bordism is strictly between the two ends. -/
theorem time_mem_Ioo_of_mem_curve (M : FramedBordism FramedPoints.empty FramedPoints.empty)
    {x : ℝ × Ambient} (hx : x ∈ M.curve) : x.1 ∈ Ioo 0 M.length := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  constructor <;> by_contra h
  · exact Finset.notMem_empty _
      ((hX (0, x) (show x.1 < δ by linarith [not_lt.1 h])).1.1 hx)
  · exact Finset.notMem_empty _
      ((hY (0, x) (show M.length - δ < x.1 by linarith [not_lt.1 h])).1.1 hx)

/-- The velocity of a smooth path in the curve and the upward vector are vectors of the surface
along the path. -/
private theorem isVectorPath_velocity_up (M : FramedBordism FramedPoints.empty FramedPoints.empty)
    {δ : ℝ → ℝ × Ambient} (hδs : ContDiff ℝ ∞ δ) (hmem : ∀ t, δ t ∈ M.curve)
    (hδ0 : ∀ t, deriv δ t ≠ 0) :
    M.toSurface.IsVectorPath (fun t ↦ (0, δ t)) (fun t ↦ (0, deriv δ t)) ∧
      M.toSurface.IsVectorPath (fun t ↦ (0, δ t)) fun _ ↦ (1, 0) := by
  have hδd : ∀ t, HasDerivAt δ (deriv δ t) t := fun t ↦
    (hδs.differentiable (by simp) t).hasDerivAt
  have htan : ∀ t, ((0 : ℝ), deriv δ t) ∈
      Submodule.span ℝ (tangentConeAt ℝ M.toSurface.carrier (0, δ t)) := fun t ↦ by
    have hc : HasDerivAt (fun t ↦ ((0 : ℝ), δ t)) (0, deriv δ t) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk (hδd t)
    have := mapsTo_span_tangentConeAt (v := (1 : ℝ)) (t := M.toSurface.carrier)
      (hc.hasFDerivAt.hasFDerivWithinAt (s := univ)) (fun t _ ↦ hmem t)
      (Submodule.subset_span (by rw [tangentConeAt_of_mem_nhds univ_mem]; trivial))
    simpa using this
  have hup : ∀ t, ((1 : ℝ), (0 : ℝ × Ambient)) ∈
      Submodule.span ℝ (tangentConeAt ℝ M.toSurface.carrier (0, δ t)) := fun t ↦ by
    refine Submodule.subset_span ?_
    have hseg : segment ℝ ((0 : ℝ), δ t) (((0 : ℝ), δ t) + (1, 0)) ⊆ M.toSurface.carrier := by
      rw [segment_eq_image']
      rintro _ ⟨r, -, rfl⟩
      have hmem : δ t ∈ M.curve := hmem t
      exact (M.mem_curve_iff _).1 (by simpa using hmem)
    simpa using mem_tangentConeAt_of_segment_subset hseg
  exact ⟨⟨continuous_const.prodMk hδs.continuous,
      continuous_const.prodMk (hδs.continuous_deriv (by simp)), hmem, htan,
      fun t h ↦ hδ0 t (congrArg Prod.snd h)⟩,
    continuous_const.prodMk hδs.continuous, continuous_const, hmem, hup,
    fun t h ↦ one_ne_zero (congrArg Prod.fst h)⟩

/-- The upward vector is nowhere in the line of the velocity of a path in the curve. -/
private theorem im_velocity_up_ne_zero (M : FramedBordism FramedPoints.empty FramedPoints.empty)
    {δ : ℝ → ℝ × Ambient}
    (hv : M.toSurface.IsVectorPath (fun t ↦ (0, δ t)) fun t ↦ (0, deriv δ t))
    (hu : M.toSurface.IsVectorPath (fun t ↦ (0, δ t)) fun _ ↦ (1, 0)) (t : ℝ) :
    ((starRingEnd ℂ) (frameCoord (M.toSurface.frame (0, δ t)) (0, deriv δ t)) *
      frameCoord (M.toSurface.frame (0, δ t)) (1, 0)).im ≠ 0 := fun h ↦ by
  set z := frameCoord (M.toSurface.frame (0, δ t)) (0, deriv δ t)
  set u := frameCoord (M.toSurface.frame (0, δ t)) (1, 0)
  have hz : z ≠ 0 := hv.frameCoord_ne_zero t
  set r : ℝ := ((starRingEnd ℂ) z * u).re / Complex.normSq z
  have hreal : (starRingEnd ℂ) z * u = (r : ℂ) * (starRingEnd ℂ z * z) := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, div_mul_cancel₀ _
      (Complex.normSq_eq_zero.not.2 hz)]
    exact Complex.ext rfl (h.trans (Complex.ofReal_im _).symm)
  have hur : u = frameCoord (M.toSurface.frame (0, δ t)) (r • ((0 : ℝ), deriv δ t)) := by
    rw [frameCoord_smul, Complex.real_smul]
    exact mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hz)
      (hreal.trans (by ring))
  have h1 := FramedSurface.comb_frameCoord (hu.mem t) (hu.tangent t)
  rw [show frameCoord (M.toSurface.frame (0, δ t)) ((1 : ℝ), (0 : ℝ × Ambient)) = _ from hur,
    FramedSurface.comb_frameCoord (hv.mem t) (Submodule.smul_mem _ r (hv.tangent t))] at h1
  simpa using congrArg Prod.fst h1

/-- A continuous function of a real variable without zeros has a constant sign. -/
private theorem exists_sign_mul_pos {f : ℝ → ℝ} (hfc : Continuous f) (hf0 : ∀ t, f t ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t, 0 < s * f t := by
  rcases (hf0 0).lt_or_gt with h0 | h0
  · refine ⟨-1, Or.inr rfl, fun t ↦ ?_⟩
    by_contra hc
    obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ t)
      hfc.continuousOn ⟨h0.le, show 0 ≤ f t by linarith⟩
    exact hf0 c hc
  · refine ⟨1, Or.inl rfl, fun t ↦ ?_⟩
    by_contra hc
    obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
      hfc.continuousOn ⟨show f t ≤ 0 by linarith, h0.le⟩
    exact hf0 c hc

/-- A connected closed framed bordism is one loop with the upward vector to its left. -/
theorem exists_isPositiveLoop (M : FramedBordism FramedPoints.empty FramedPoints.empty) 
    (hM : IsPreconnected M.curve) (hne : M.curve.Nonempty) :
    ∃ γ : ℝ → ℝ × Ambient, ContDiff ℝ ∞ γ ∧ M.IsPositiveLoop γ (deriv γ) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨δ, hδ, -, hrange, hcase⟩ := MooreBordism.exists_isCurve (M := M.oriented) hp
  have hnox : ∀ x, x ∉ (FramedPoints.orientedPoints FramedPoints.empty).toSubmanifold.carrier :=
      fun x hx ↦ by
    rw [FramedPoints.carrier_orientedPoints] at hx
    exact Finset.notMem_empty _ hx
  obtain ⟨T, hT, hper, hinj, -⟩ := hcase.resolve_right fun h ↦ by
    rcases h.2 δ (Or.inl rfl) with ⟨x, hx, -⟩ | ⟨x, hx, -⟩ <;> exact hnox x hx
  have hδs : ContDiff ℝ ∞ δ := hδ.contDiff
  have hδd : ∀ t, HasDerivAt δ (deriv δ t) t := fun t ↦
    (hδs.differentiable (by simp) t).hasDerivAt
  have hδ0 : ∀ t, deriv δ t ≠ 0 := fun t h ↦ by
    have he : HasDerivAt (⇑timeSpaceEquiv ∘ δ) (timeSpaceEquiv (deriv δ t)) t :=
      timeSpaceEquiv.hasFDerivAt.comp_hasDerivAt t (hδd t)
    have hn := IsUnitCurve.norm_deriv hδ t (mem_univ t)
    rw [he.deriv, h, map_zero, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨hv, hu⟩ := isVectorPath_velocity_up M hδs hδ.mem hδ0
  -- the upward vector is off the velocity, on a constant side
  set f : ℝ → ℝ := fun t ↦
    ((starRingEnd ℂ) (frameCoord (M.toSurface.frame (0, δ t)) (0, deriv δ t)) *
      frameCoord (M.toSurface.frame (0, δ t)) (1, 0)).im with hf
  have hfc : Continuous f := Complex.continuous_im.comp
    ((Complex.continuous_conj.comp hv.continuous_frameCoord).mul hu.continuous_frameCoord)
  have hf0 : ∀ t, f t ≠ 0 := im_velocity_up_ne_zero M hv hu
  obtain ⟨s, hs, hpos⟩ := exists_sign_mul_pos hfc hf0
  have hc0 : s * T ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hT.ne'
  set γ : ℝ → ℝ × Ambient := fun t ↦ δ (s * T * t) with hγ
  have hγd : ∀ t, HasDerivAt γ ((s * T) • deriv δ (s * T * t)) t := fun t ↦
    (hδd _).scomp t (by simpa using (hasDerivAt_id t).const_mul (s * T))
  have hγs : ContDiff ℝ ∞ γ := hδs.comp (contDiff_const.mul contDiff_id)
  have hper' : ∀ (n : ℤ) (a : ℝ), δ (a + n * T) = δ a := fun n a ↦ hper.int_mul n a
  have hperγ : Periodic γ 1 := fun t ↦ by
    rcases hs with rfl | rfl
    · exact (congrArg δ (by ring)).trans (hper' 1 (1 * T * t))
    · exact (congrArg δ (by ring)).trans (hper' (-1) (-1 * T * t))
  refine ⟨γ, hγs, fun t ↦ (hγs.differentiable (by simp) t).hasDerivAt,
    hγs.continuous_deriv (by simp), fun t ↦ ?_, hperγ, fun t ↦ hδ.mem _, fun a b h ↦ ?_,
    fun x hx ↦ ?_, fun t ↦ ?_⟩
  · rw [← deriv_comp_add_const, show (fun x ↦ γ (x + 1)) = γ from funext hperγ]
  · have hab : δ (toIcoMod hT 0 (s * T * a)) = δ (toIcoMod hT 0 (s * T * b)) := by
      simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      rw [hper.sub_int_mul_eq, hper.sub_int_mul_eq]
      exact h
    have := hinj (by simpa using toIcoMod_mem_Ico hT 0 (s * T * a))
      (by simpa using toIcoMod_mem_Ico hT 0 (s * T * b)) hab
    simp only [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at this
    rcases hs with rfl | rfl
    · refine ⟨toIcoDiv hT 0 (1 * T * b) - toIcoDiv hT 0 (1 * T * a), ?_⟩
      refine mul_left_cancel₀ hc0 ?_
      push_cast
      linear_combination -this
    · refine ⟨toIcoDiv hT 0 (-1 * T * a) - toIcoDiv hT 0 (-1 * T * b), ?_⟩
      refine mul_left_cancel₀ hc0 ?_
      push_cast
      linear_combination -this
  · have : x ∈ range δ := by
      rw [hrange]
      exact (hM.connectedComponentIn hp).symm ▸ hx
    obtain ⟨a, rfl⟩ := this
    exact ⟨a / (s * T), by simp only [hγ, mul_div_cancel₀ _ hc0]⟩
  · rw [(hγd t).deriv, show ((0 : ℝ), (s * T) • deriv δ (s * T * t)) =
      (s * T) • ((0 : ℝ), deriv δ (s * T * t)) by simp, frameCoord_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul, mul_right_comm]
    exact mul_pos (hpos _) hT

/-- Loops with the upward vector to their left around all circles of a bordism, with the numbers
of turns of their velocities. -/
structure LoopSystem {X Y : FramedPoints} (M : FramedBordism X Y) {ι : Type} (n : ι → ℤ) where
  /-- The loops. -/
  loop : ι → ℝ → ℝ × Ambient
  contDiff : ∀ i, ContDiff ℝ ∞ (loop i)
  periodic : ∀ i, Periodic (loop i) 1
  injective_mod : ∀ i a b, loop i a = loop i b → ∃ k : ℤ, b = a + k
  mem : ∀ i t, loop i t ∈ M.curve
  disjoint : Pairwise (Disjoint on fun i ↦ range (loop i))
  subset_range : M.curve ⊆ ⋃ i, range (loop i)
  positive : ∀ i t, 0 < ((starRingEnd ℂ)
    (frameCoord (M.toSurface.frame (0, loop i t)) (0, deriv (loop i) t)) *
      frameCoord (M.toSurface.frame (0, loop i t)) (1, 0)).im
  turning : ∀ i, M.loopTurning (loop i) (deriv (loop i)) = n i

/-- The velocity of a positive loop does not vanish. -/
theorem LoopSystem.deriv_ne_zero {X Y : FramedPoints} {M : FramedBordism X Y} {ι : Type}
    {n : ι → ℤ} (L : M.LoopSystem n) (i : ι) (t : ℝ) : deriv (L.loop i) t ≠ 0 := fun h ↦ by
  have := L.positive i t
  rw [h, show ((0 : ℝ), (0 : ℝ × Ambient)) = 0 from rfl,
    show frameCoord (M.toSurface.frame (0, L.loop i t)) 0 = 0 by
      simpa using frameCoord_smul (M.toSurface.frame (0, L.loop i t)) 0 0] at this
  simp at this

end FramedBordism

namespace FramedModel

open FramedBordism

/-- A family of loops with one more in front is disjoint if the family is and the new one misses
each of them. -/
private theorem pairwise_disjoint_cons {α : Type*} {n : ℕ} {γ : ℝ → α} {σ : Fin n → ℝ → α}
    (h : ∀ i, Disjoint (range γ) (range (σ i)))
    (hσ : Pairwise (Disjoint on fun i ↦ range (σ i))) :
    Pairwise (Disjoint on fun i ↦ range ((Fin.cons γ σ : Fin (n + 1) → ℝ → α) i)) :=
  fun i j hij ↦ by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd rfl hij
    · simpa [Function.onFun] using h _
    · simpa [Function.onFun] using (h _).symm
    · simpa [Function.onFun] using hσ fun h ↦ hij (congrArg Fin.succ h)

/-- A point of the curve of a composite is one of the first factor, or of the second one moved. -/
private theorem mem_curve_comp_or {M N : FramedBordism FramedPoints.empty FramedPoints.empty}
    {x : ℝ × Ambient} (hx : x ∈ (M.comp N).curve) :
    x ∈ M.curve ∨ x - (M.length, 0) ∈ N.curve := by
  rcases le_or_gt x.1 M.length with h | h
  · exact .inl ((agreeOn_comp_of_le M N ((0 : ℝ), x) h).1.1 hx)
  · right
    have h' := (agreeOn_comp_of_gt M N ((0 : ℝ), x) h).1.1 hx
    rw [FramedSurface.mem_translate] at h'
    change ((0 : ℝ), x - (M.length, (0 : Ambient))) ∈ N.toSurface.carrier
    convert h' using 1
    simp [Prod.ext_iff]

/-- A composite of standard circles has positive loops, turning as its circles are turned. -/
theorem exists_loopSystem_composeList :
    ∀ l : List ℤ, Nonempty ((composeList circleTurn l).LoopSystem fun i : Fin l.length ↦ l.get i)
  | [] => ⟨{
      loop := fun i ↦ i.elim0
      contDiff := fun i ↦ i.elim0
      periodic := fun i ↦ i.elim0
      injective_mod := fun i ↦ i.elim0
      mem := fun i ↦ i.elim0
      disjoint := fun i ↦ i.elim0
      subset_range := fun _ hx ↦ absurd hx (Finset.notMem_empty _)
      positive := fun i ↦ i.elim0
      turning := fun i ↦ i.elim0 }⟩
  | n :: l => by
    obtain ⟨L⟩ := exists_loopSystem_composeList l
    obtain ⟨γ, hγ, hloop⟩ := exists_isPositiveLoop (circleTurn n)
      (curve_circleTurn n ▸ isPreconnected_coev_comp_ev) ⟨_, middle_mem_circleTurn n⟩
    have hA : ∀ t, (γ t).1 ≤ (circleTurn n).length := fun t ↦
      (time_mem_Ioo_of_mem_curve _ (hloop.mem t)).2.le
    have hframeA : ∀ t, ((circleTurn n).comp (composeList circleTurn l)).toSurface.frame (0, γ t)
        = (circleTurn n).toSurface.frame (0, γ t) :=
      fun t ↦ (agreeOn_comp_of_le (circleTurn n) (composeList circleTurn l) ((0 : ℝ), γ t) (hA t)).2
    set σ : Fin l.length → ℝ → ℝ × Ambient := fun i t ↦ L.loop i t + ((circleTurn n).length, 0)
    have hlate : ∀ i t, (circleTurn n).length < (σ i t).1 := fun i t ↦ by
      change (circleTurn n).length < (L.loop i t).1 + (circleTurn n).length
      linarith [(time_mem_Ioo_of_mem_curve _ (L.mem i t)).1]
    have hframeB : ∀ i t,
        ((circleTurn n).comp (composeList circleTurn l)).toSurface.frame (0, σ i t) =
          (composeList circleTurn l).toSurface.frame (0, L.loop i t) := fun i t ↦ by
      rw [(agreeOn_comp_of_gt (circleTurn n) (composeList circleTurn l) ((0 : ℝ), σ i t)
        (hlate i t)).2]
      change (composeList circleTurn l).toSurface.frame
        (((0 : ℝ), σ i t) - (0, ((circleTurn n).length, 0))) = _
      simp [σ]
    have hsep : ∀ i, Disjoint (range γ) (range (σ i)) := fun i ↦ disjoint_left.2 <| by
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact absurd (hA s) (not_le.2 (ht ▸ hlate i t))
    have hσd : ∀ i, deriv (σ i) = deriv (L.loop i) := fun i ↦ funext fun t ↦
      deriv_add_const _
    refine ⟨{
      loop := Fin.cons γ σ
      contDiff := Fin.cases hγ fun i ↦ (L.contDiff i).add contDiff_const
      periodic := Fin.cases hloop.periodic fun i t ↦ congrArg (· + _) (L.periodic i t)
      injective_mod := Fin.cases hloop.injective_mod fun i a b h ↦
        L.injective_mod i a b (add_right_cancel h)
      mem := Fin.cases
        (fun t ↦ (agreeOn_comp_of_le (circleTurn n) (composeList circleTurn l) ((0 : ℝ), γ t)
          (hA t)).1.2 (hloop.mem t))
        fun i t ↦ (agreeOn_comp_of_gt (circleTurn n) (composeList circleTurn l) ((0 : ℝ), σ i t)
          (hlate i t)).1.2 (by
            rw [FramedSurface.mem_translate]
            simpa [σ, FramedBordism.curve] using L.mem i t)
      disjoint := ?_
      subset_range := fun x hx ↦ ?_
      positive := Fin.cases (fun t ↦ ?_) fun i t ↦ ?_
      turning := Fin.cases ?_ fun i ↦ ?_ }⟩
    · exact pairwise_disjoint_cons hsep fun i j hij ↦ disjoint_left.2 <| by
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact disjoint_left.1 (L.disjoint hij) ⟨s, rfl⟩ ⟨t, add_right_cancel ht⟩
    · rcases mem_curve_comp_or hx with h | h
      · obtain ⟨t, rfl⟩ := hloop.subset_range h
        exact mem_iUnion.2 ⟨0, t, rfl⟩
      · obtain ⟨i, t, ht⟩ := mem_iUnion.1 (L.subset_range h)
        exact mem_iUnion.2 ⟨i.succ, t, by simp [σ, ht]⟩
    · simpa only [Fin.cons_zero, composeList, hframeA] using hloop.positive t
    · simpa only [Fin.cons_succ, composeList, hframeB, hσd] using L.positive i t
    · rw [Fin.cons_zero]
      refine Eq.trans ?_ (loopTurning_circleTurn hloop)
      simp only [loopTurning, FramedSurface.pathTurning, composeList, hframeA]
      rfl
    · rw [Fin.cons_succ]
      refine Eq.trans ?_ (L.turning i)
      simp only [loopTurning, FramedSurface.pathTurning, composeList, hframeB, hσd]

/-- The surface of a framed 2-bordism from a composite of standard circles to nothing has a
capping keeping its orientation in whose positive charts the end at the circle turned `n` times
has degree `n + 1`. -/
theorem exists_capping_composeList {l : List ℤ} {N : FramedBordism FramedPoints.empty
    FramedPoints.empty}
    (hN : N.toSurface.carrier = ∅) (S : FramedTwoBordism (composeList circleTurn l) N) :
    ∃ C : EndCapping S.toSurface.orientation.Space (Fin l.length),
      IsOrientationPreserving S.toSurface.orientation.orientation C.surface.orientation C.incl ∧
      ∀ (g m : ℕ) (e : Fin g → ℝ × ℝ → S.toSurface.orientation.Space) (K : CutChart C e m),
        (∀ i, IsAnnularBand (𝓡 2) (e i)) → K.IsPositive S.toSurface.coframe →
        ∀ i : Fin l.length, K.HasDegree S.toSurface.coframe (.inr i) (l.get i + 1) := by
  obtain ⟨L⟩ := exists_loopSystem_composeList l
  have hlift : ∀ i t, ∃ x : (composeList circleTurn l).oriented.toSubmanifold.Space,
      (composeList circleTurn l).oriented.toSubmanifold.incl x = L.loop i t := fun i t ↦ ⟨⟨_,
          L.mem i t⟩, rfl⟩
  choose g hg using hlift
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (g i) := fun i ↦
    (composeList circleTurn l).oriented.toSubmanifold.contMDiff_of_incl (by
      rw [show (composeList circleTurn l).oriented.toSubmanifold.incl ∘ g i = L.loop i from
        funext (hg i)]
      exact (L.contDiff i).contMDiff)
  let γ : Fin l.length → SimpleClosedCurve (𝓡 1) (composeList circleTurn
      l).oriented.toSubmanifold.Space := fun i ↦
    { toFun := g i
      contMDiff_toFun := hsm i
      periodic := fun t ↦ (composeList circleTurn l).oriented.toSubmanifold.incl_injective (by
        rw [hg, hg]; exact L.periodic i t)
      injective_mod := fun a b h ↦ L.injective_mod i a b (by rw [← hg, ← hg, h])
      immersion := fun t h ↦ L.deriv_ne_zero i t <| by
        have h1 := mfderiv_comp t
          (((composeList circleTurn l).oriented.toSubmanifold.contMDiff_incl _).mdifferentiableAt
              (by simp))
          ((hsm i t).mdifferentiableAt (by simp))
        rw [show (composeList circleTurn l).oriented.toSubmanifold.incl ∘ g i = L.loop i from
            funext (hg i),
          mfderiv_eq_fderiv] at h1
        rw [← fderiv_apply_one_eq_deriv]
        exact (DFunLike.congr_fun h1 (1 : ℝ)).trans
          ((congrArg ((composeList circleTurn l).oriented.toSubmanifold.tangentMap (g i t)) h).trans
            (map_zero _)) }
  have hd : Pairwise (Disjoint on fun i ↦ (γ i).range) := fun i j hij ↦ disjoint_left.2 <| by
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact disjoint_left.1 (L.disjoint hij) ⟨s, rfl⟩
      ⟨t, (hg j t).symm.trans ((congrArg _ ht).trans (hg i s))⟩
  have hcover : ⋃ i, (γ i).range = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (L.subset_range ((composeList circleTurn
        l).oriented.toSubmanifold.incl_mem x))
    exact mem_iUnion.2 ⟨i, t, (composeList circleTurn l).oriented.toSubmanifold.incl_injective
        ((hg i t).trans ht)⟩
  obtain ⟨C, hC, hdeg⟩ := exists_capping_hasDegree S rfl rfl hN γ hd hcover
  refine ⟨C, hC, fun k m e K he hpos i ↦ hdeg k m e K he hpos i _ 1 0 ?_ ?_⟩
  · simpa [circlePoint, γ, hg] using L.positive i 0
  · rw [show (composeList circleTurn l).toSurface.pathTurning _ _ 0 1 = (composeList circleTurn
      l).loopTurning (L.loop i) (deriv (L.loop i)) by
      rw [show (composeList circleTurn l).circlePoint (γ i) = fun t ↦ ((0 : ℝ), L.loop i t) from
        funext fun t ↦ by simp [circlePoint, γ, hg]]
      simp [loopTurning, γ, hg], L.turning i]
    simp

end FramedModel

end CobordismLow

end
