/-
Curves in the cotangent bundle of three-space that stay where the structure is flat.
-/
import Canon.Lemmas.BareCurves.NonnegForms
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.BareCurves.Path.FlatBall

/-!
# Curves in the flat part of the cotangent bundle

The symplectic form of the cotangent bundle has a primitive that vanishes on the zero section, so no
curve has its boundary there.  When the shifted conormal of a knot is far from the zero section and
the almost complex structure is flat with a small slope off this section, a curve of bounded area
stays in the flat part.

## Main results

* `BareCurves.isEmpty_of_boundary_zeroSection`
* `BareCurves.exists_forall_lt_norm_snd`
-/

open KnotContact Manifold Set SkeinCount TopologicalSpace
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped RealInnerProductSpace

namespace BareCurves

/-- The values of a positive form on complex lines. -/
private theorem apply_nonneg {A : Phase →L[ℝ] Phase} (h : ∀ v, v ≠ 0 → 0 < phaseForm ![v, A v])
    (v : Phase) : 0 ≤ phaseForm ![v, A v] := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact (phaseForm.map_coord_zero 0 rfl).ge
  · exact (h v hv).le

/-- **No curve has its boundary on the zero section.** -/
theorem isEmpty_of_boundary_zeroSection {u : BareMap {q : Phase | q.2 = 0}}
    {J' : u.carrier → EndoField Phase Phase} (hu : u.IsHolomorphic J')
    (hJ' : ∀ p v, v ≠ 0 → 0 < phaseForm ![v, J' p (u.toFun p) v]) : IsEmpty u.carrier := by
  let B : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (.snd ℝ Space Space) (.fst ℝ Space Space)
  have hB (v w : Phase) : B v w - B w v = phaseForm ![v, w] := (phaseForm_apply v w).symm
  let d (q : u.carrier) : Phase :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun q (EuclideanSpace.single 1 (1 : ℝ))
  have hd (q) : partialDeriv u.toFun 0 q = J' q (u.toFun q) (d q) := hu.2 q
  have hκ (q) (j) : partialDeriv (fun q => B (u.toFun q)) j q = B (partialDeriv u.toFun j q) :=
    DFunLike.congr_fun (B.hasFDerivAt.hasMFDerivAt.comp q
      ((hu.1 q).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
  have h0 (q) : partialDeriv (fun q => B (u.toFun q)) 1 q (partialDeriv u.toFun 0 q) -
      partialDeriv (fun q => B (u.toFun q)) 0 q (partialDeriv u.toFun 1 q) =
        phaseForm ![d q, J' q (u.toFun q) (d q)] := by
    rw [hκ, hκ, hB, hd]
    rfl
  have h1 := wedge_eq_zero_of_nonneg hu.1 (B.contDiff.contMDiff.comp hu.1) (fun q hq => by
    have h2 : (u.toFun q).2 = 0 := u.mapsTo_boundary hq
    change ⟪(u.toFun q).2, _⟫ = 0
    rw [h2, inner_zero_left]) fun q =>
      (apply_nonneg (hJ' q) _).trans_eq (h0 q).symm
  have h2 (q) : mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun q = 0 := by
    have h3 : d q = 0 := by
      by_contra h
      exact (hJ' q (d q) h).ne' ((h0 q).symm.trans (sub_eq_zero.2 (h1 q)))
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
    have hi : partialDeriv u.toFun i q = 0 := by
      fin_cases i
      · exact (hd q).trans (by rw [h3]; exact map_zero _)
      · exact h3
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact hi
  refine ⟨fun p => ?_⟩
  have h6 : IsClopen {q | u.toFun q = u.toFun p} := by
    refine ⟨isClosed_eq u.continuous_toFun continuous_const, isOpen_iff_mem_nhds.2 fun q hq => ?_⟩
    filter_upwards [eventually_eq_of_mfderiv_eq_zero (I := 𝓡∂ 2) isOpen_univ
      (fun q _ => (hu.1 q).mdifferentiableAt (by simp)) (fun q _ => h2 q) (mem_univ q)] with q' h
    exact h.trans hq
  obtain ⟨q, hq, hne⟩ := u.isBare p
  exact hne (h6.connectedComponent_subset rfl hq)

/-- **Curves stay in the flat part** of the cotangent bundle of three-space, for a small slope. -/
theorem exists_forall_lt_norm_snd : ∃ c > 0, ∀ {K : SpaceKnot} {b : ℝ → ℝ}
    {J : EndoField Phase Phase} {r h κ A : ℝ}, (∀ t, ‖K 0 t‖ ≤ r) → 0 < h → 0 < κ → A * κ ≤ c * h →
    (∀ q ∈ knotConormal K b, 4 * h ≤ ‖q.2‖) → (∀ q, h ≤ ‖q.2‖ → J q = slopeStructure (κ * ‖q.2‖)) →
    ∀ (u : BareMap ({q | q.2 = 0} ∪ knotConormal K b)) (J' : u.carrier → EndoField Phase Phase),
      (∀ p v, v ≠ 0 → 0 < phaseForm ![v, J' p (u.toFun p) v]) →
      (∀ p, IsWithin phase J (1 / 10) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
      u.IsHolomorphic J' → area u phase ≤ A →
      ∀ p, ‖(u.toFun p).1‖ ≤ r + 1 / κ ∧ 2 * h < ‖(u.toFun p).2‖ := by
  obtain ⟨c, hc, hcE⟩ := exists_forall_mul_norm_le_area Phase Phase
  refine ⟨c, hc, fun {K b J r h κ A} hK hh hκ hA hb hJ u J' hJ' hw hu huA => ?_⟩
  -- no point at the edge of the flat part
  have key (q : u.carrier) (hq : 2 * h ≤ ‖(u.toFun q).2‖) :
      ‖(u.toFun q).1‖ ≤ r + 1 / κ ∧ ‖(u.toFun q).2‖ ≠ 2 * h := by
    by_contra hne
    let O : Set Phase := {x | ‖x.1 - (u.toFun q).1‖ < 1 / (2 * κ) ∧
      ‖x.2 - (u.toFun q).2‖ < ‖(u.toFun q).2‖ / 2}
    have hy (x) (hx : x ∈ O) : h < ‖x.2‖ := by
      have h1 := norm_sub_norm_le (u.toFun q).2 x.2
      rw [norm_sub_rev] at h1
      linarith [hx.2]
    have hO : IsOpen O :=
      (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
        (isOpen_lt (continuous_snd.sub continuous_const).norm continuous_const)
    have hq0 : 0 < ‖(u.toFun q).2‖ := by linarith
    have h1 := hcE phase J _ u J' O id κ q hκ hO
      ⟨by simpa using hκ, by simpa using norm_pos_iff.1 hq0⟩ contMDiffOn_id (injOn_id O)
      (norm_pos_iff.1 hq0) ?_ (fun x hx => hx) ?_ hu (fun q => ?_) (fun x hx => ?_)
      fun q _ => hw q
    · have h2 : κ * area u phase ≤ c * h :=
        (mul_le_mul_of_nonneg_left huA hκ.le).trans (by rwa [mul_comm])
      have h3 := mul_le_mul_of_nonneg_left hq hc.le
      change c * ‖(u.toFun q).2‖ ≤ _ at h1
      nlinarith
    · have h2 : {x : Phase | x ∈ O ∧ ‖(id x).1 - (id (u.toFun q)).1‖ ≤ 1 / (4 * κ) ∧
          ‖(id x).2 - (id (u.toFun q)).2‖ ≤ ‖(id (u.toFun q)).2‖ / 4} =
          {x | ‖x.1 - (u.toFun q).1‖ ≤ 1 / (4 * κ)} ∩
            {x | ‖x.2 - (u.toFun q).2‖ ≤ ‖(u.toFun q).2‖ / 4} := by
        ext x
        refine ⟨fun hx => hx.2, fun hx => ⟨⟨hx.1.trans_lt ?_, hx.2.trans_lt (by linarith)⟩, hx⟩⟩
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      rw [h2]
      exact (isClosed_le (continuous_fst.sub continuous_const).norm continuous_const).inter
        (isClosed_le (continuous_snd.sub continuous_const).norm continuous_const)
    · refine disjoint_left.2 fun x hx hxL => ?_
      have h2 := hy x hx
      rcases hxL with h3 | h3
      · rw [show x.2 = 0 from h3, norm_zero] at h2
        exact hh.not_gt h2
      · obtain ⟨t, ht, -⟩ := id h3
        rcases not_and_or.1 hne with h4 | h4
        · have h5 := norm_sub_norm_le (u.toFun q).1 x.1
          have h6 : 1 / (2 * κ) ≤ 1 / κ := one_div_le_one_div_of_le hκ (by linarith)
          rw [norm_sub_rev] at h5
          linarith [hx.1, ht ▸ hK t]
        · have h5 := norm_sub_norm_le x.2 (u.toFun q).2
          linarith [hx.2, hb x h3, not_not.1 h4]
    · exact (apply_nonneg (hJ' q) _).trans_eq (areaDensity_eq_of_isHolomorphic phase hu q).symm
    · have h2 : κ * ‖x.2‖ ≠ 0 := (mul_pos hκ (hh.trans (hy x hx))).ne'
      have h3 (v : Phase) : J x v = slopeStructure (κ * ‖x.2‖) v :=
        congrArg (fun A : Phase →L[ℝ] Phase => A v) (hJ x (hy x hx).le)
      have h4 (v : Phase) : 0 ≤ phaseForm ![v, slopeStructure (κ * ‖x.2‖) v] := by
        rw [phaseForm_apply_slopeStructure]
        positivity
      refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v v' => ?_⟩
      · exact (h3 _).trans ((congrArg _ (h3 v)).trans (slopeStructure_slopeStructure h2 v))
      · exact (h4 v).trans_eq (congrArg (fun w : Phase => phaseForm ![v, w]) (h3 v).symm)
      · rw [mfderiv_id]
        exact h3 v
      · rw [mfderiv_id]
        refine (abs_nonpos_iff.2 (sub_self _)).trans ?_
        positivity
  have hD : IsClopen {q | 2 * h < ‖(u.toFun q).2‖} := by
    have h1 : {q | 2 * h < ‖(u.toFun q).2‖} = {q | 2 * h ≤ ‖(u.toFun q).2‖} := by
      ext q
      exact ⟨fun hq => (show 2 * h < ‖(u.toFun q).2‖ from hq).le,
        fun hq => lt_of_le_of_ne hq (key q hq).2.symm⟩
    have h2 : Continuous fun q => ‖(u.toFun q).2‖ := u.continuous_toFun.snd.norm
    exact ⟨h1 ▸ isClosed_le continuous_const h2, isOpen_lt continuous_const h2⟩
  -- the rest has its boundary on the zero section
  let U : Opens u.carrier := ⟨{q | 2 * h < ‖(u.toFun q).2‖}ᶜ, hD.compl.isOpen⟩
  have hU := isEmpty_of_boundary_zeroSection (u := part u U hD.compl.isClosed fun q hq hqb =>
      (u.mapsTo_boundary hqb).resolve_right fun h1 =>
        hq (show 2 * h < ‖(u.toFun q).2‖ by linarith [hb _ h1]))
    (isHolomorphic_part hu) fun q => hJ' q.1
  intro p
  have hp : 2 * h < ‖(u.toFun p).2‖ := by
    by_contra h1
    exact hU.false ⟨p, h1⟩
  exact ⟨(key p hp.le).1, hp⟩

end BareCurves
