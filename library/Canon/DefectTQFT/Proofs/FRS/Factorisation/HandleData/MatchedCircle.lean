/-
Doubles of a sheet cut along a circle with the equation of a double of the sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.DoubleExists
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.MatchedDouble
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheetPart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Circle
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Matched doubles over a cut circle

On what is left of a sheet cut along a circle the ratio of the equations of two doubles is smooth
and positive.  The caps lie inside, so there it continues, through the logarithms of the
equations, to the constant `1` beyond the band.  The rescaled double has the equation of the double
of the sheet off the circle, and the caps and the map over it make the two doubles match.

## Main results

* `DefectTQFT.FRS.CircleCut.exists_matchedDouble`: the matched double.
* `DefectTQFT.FRS.CircleCut.IsFoldedData.matches`: handle data over equal equations match the
  doubles over the rest.
* `DefectTQFT.FRS.CircleCut.exists_matched_handleData`: handle data whose doubles match.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter DGGPR
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'}

/-- The weight of the ratio on a cap: `1` up to the circle, `0` beyond the band. -/
def capBlend (r : ℝ) (b : Bool) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 3 / r * (side b * p.2.2))

theorem contDiff_capBlend (r : ℝ) (b : Bool) : ContDiff ℝ ∞ (capBlend r b) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_const.mul contDiff_snd.snd)))

omit [RightRigidCategory C] in
/-- The logarithm of the ratio of the equations, blended to `0` beyond the band, is smooth on a
cap. -/
theorem CircleCut.contMDiffAt_blend (hf : IsCircleCollar X f r)
    (Y : CircleCut X f r i j i' j' φ φ') (D : Double X) (E : Double Y.sheet) (b : Bool)
    {w : S2} (hw : spacePoint w ∈ sphereCap r b) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z => capBlend r b (spacePoint z) *
      Real.log (D.height (f (spacePoint z)) / E.height (Y.cap b (spacePoint z)))) w := by
  obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth b
  have hcap : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z => E.height (Y.cap b (spacePoint z))) w :=
    (E.isBoundaryDefining.contMDiff _).comp w
      ((hs.contMDiffAt (hO.mem_nhds (hsub hw))).comp w contMDiff_spacePoint.contMDiffAt)
  rcases lt_or_ge (side b * (spacePoint w).2.2) r with hlt | hge
  · have hann : spacePoint w ∈ equatorialAnnulus r := by
      have h := hw.2
      refine ⟨hw.1, abs_lt.2 ⟨?_, ?_⟩⟩ <;> cases b <;> simp [side] at hlt h <;> linarith
    have hpos : 0 < D.height (f (spacePoint w)) :=
      D.height_pos (hf.interior ⟨_, hann, rfl⟩)
    refine ((contDiff_capBlend r b).comp_contMDiff contMDiff_spacePoint).contMDiffAt.mul
      (ContDiffAt.comp_contMDiffAt (g := Real.log)
        (Real.contDiffAt_log.2 (div_pos hpos (E.height_pos (Y.cap_positive b _ hw).1)).ne') ?_)
    exact ((D.isBoundaryDefining.contMDiff _).comp w
      ((hf.contMDiffAt_of_mem hann).comp w contMDiff_spacePoint.contMDiffAt)).div₀ hcap
        (E.height_pos (Y.cap_positive b _ hw).1).ne'
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hr := hf.width.1
    have ho : IsOpen {z : S2 | 2 * r / 3 < side b * (spacePoint z).2.2} :=
      isOpen_lt continuous_const (continuous_const.mul
        (continuous_snd.comp (continuous_snd.comp contMDiff_spacePoint.continuous)))
    filter_upwards [ho.mem_nhds (show 2 * r / 3 < side b * (spacePoint w).2.2 by linarith)]
      with z hz
    have h0 : 2 - 3 / r * (side b * (spacePoint z).2.2) ≤ 0 := by
      have hz' : 2 * r / 3 < side b * (spacePoint z).2.2 := hz
      rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    show capBlend r b (spacePoint z) * _ = 0
    rw [capBlend, Real.smoothTransition.zero_of_nonpos h0, zero_mul]

omit [RightRigidCategory C] in
/-- **A double of the cut sheet with the equation of `D` off the circle.** -/
theorem CircleCut.exists_matchedDouble (hf : IsCircleCollar X f r)
    (Y : CircleCut X f r i j i' j' φ φ') (D : Double X) (E : Double Y.sheet) :
    ∃ E' : Double Y.sheet, ∀ x ∉ f '' equator, E'.height (Y.rest x) = D.height x := by
  classical
  have hr := hf.width.1
  set U : Set X.carrier := (f '' equator)ᶜ
  have hUo : IsOpen U := hf.isClosed_circle.isOpen_compl
  obtain ⟨m, hm, hmh⟩ := Manifold.HalfSpace.exists_contMDiffOn_pos_eq_mul hUo
    (h := E.height ∘ Y.rest) (h' := D.height)
    (fun x hx => ((E.isBoundaryDefining.contMDiff _).comp x
      (Y.rest_smooth x hx).1).contMDiffWithinAt)
    (fun x _ => E.isBoundaryDefining.nonneg _)
    (fun x hx => (E.isBoundaryDefining.eq_zero_iff _).trans (Y.rest_smooth x hx).2.2)
    (fun x hx hb h0 => by
      refine E.isBoundaryDefining.mfderiv_ne_zero _ ((Y.rest_smooth x hx).2.2.2 hb) ?_
      have hl := Y.isLocalDiffeomorphAt_rest hf hx
      ext v
      obtain ⟨a, rfl⟩ := (hl.bijective_mfderiv (by simp)).2 v
      rw [← mfderiv_comp_apply x (E.isBoundaryDefining.contMDiff.mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp)), h0]
      rfl)
    D.isBoundaryDefining.contMDiff.contMDiffOn (fun x _ => D.isBoundaryDefining.nonneg x)
    (fun x _ => D.isBoundaryDefining.eq_zero_iff x)
    (fun x _ => D.isBoundaryDefining.mfderiv_ne_zero x)
  let blend : Bool → ℝ × ℝ × ℝ → ℝ := fun b p =>
    capBlend r b p * Real.log (D.height (f p) / E.height (Y.cap b p))
  let q : Y.sheet.carrier → ℝ := fun y =>
    if h : ∃ x ∈ U, Y.rest x = y then m h.choose
    else if h' : ∃ b, ∃ p ∈ sphereCap r b, Y.cap b p = y then
      Real.exp (blend h'.choose h'.choose_spec.choose)
    else 1
  have hqrest : ∀ x ∈ U, q (Y.rest x) = m x := fun x hx => by
    have h : ∃ x' ∈ U, Y.rest x' = Y.rest x := ⟨x, hx, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    exact congrArg m (Y.rest_injOn h.choose_spec.1 hx h.choose_spec.2)
  have hqcap : ∀ b, ∀ p ∈ sphereCap r b, q (Y.cap b p) = Real.exp (blend b p) := fun b p hp => by
    by_cases h : ∃ x ∈ U, Y.rest x = Y.cap b p
    · obtain ⟨x, hx, e⟩ := h
      obtain ⟨hneg, rfl⟩ := (Y.overlap x hx b p hp).1 e
      rw [← e, hqrest _ hx]
      have hE := E.height_pos (Y.cap_positive b p hp).1
      have hm' := (hmh _ hx).2
      rw [Function.comp_apply, e] at hm'
      have h1 : capBlend r b p = 1 := Real.smoothTransition.one_of_one_le (by
        have h : 3 / r * (side b * p.2.2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
        linarith)
      show _ = Real.exp (capBlend r b p * _)
      rw [h1, _root_.one_mul, hm', mul_div_assoc, div_self hE.ne', _root_.mul_one,
        Real.exp_log (hmh _ hx).1]
    · have h' : ∃ c, ∃ p' ∈ sphereCap r c, Y.cap c p' = Y.cap b p := ⟨b, p, hp, rfl⟩
      show dite _ _ _ = _
      rw [dif_neg h, dif_pos h']
      obtain ⟨h1, h2⟩ := Y.cap_injective _ _ _ _ h'.choose_spec.choose_spec.1 hp
        h'.choose_spec.choose_spec.2
      rw [h2, h1]
  have hq : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ q := by
    intro y
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
        (Y.isLocalDiffeomorphAt_rest hf hx) ?_
      exact (hm.contMDiffAt (hUo.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hUo.mem_nhds hx) hqrest)
    · have hsp : spacePoint (ofSpace p) = p := spacePoint_ofSpace hp.1
      have h := Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (ψ := q)
        (Y.isLocalDiffeomorphAt_cap b hp)
        ((Real.contDiff_exp.contDiffAt.comp_contMDiffAt
          (Y.contMDiffAt_blend hf D E b (hsp.symm ▸ hp))).congr_of_eventuallyEq
            ((eventually_mem_sphereCap b hp).mono fun z hz => hqcap b _ hz))
      rwa [Function.comp_apply, hsp] at h
  have hq0 : ∀ y, 0 < q y := fun y => by
    rcases Y.cover y with ⟨x, hx, rfl⟩ | ⟨b, p, hp, rfl⟩
    · exact (hqrest x hx).symm ▸ (hmh x hx).1
    · exact (hqcap b p hp).symm ▸ Real.exp_pos _
  exact ⟨E.rescale q hq hq0, fun x hx =>
    (congrArg (· * E.height (Y.rest x)) (hqrest x hx)).trans (hmh x hx).2.symm⟩

/-- Handle data over equal equations match the doubles over the rest. -/
theorem CircleCut.IsFoldedData.matches {Y : CircleCut X f r i j i' j' φ φ'} {θ : 𝟭 C ≅ 𝟭 C}
    {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {D : Double X} {D' : Double Y.sheet} {P : ArcPairs D'.surface}
    {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
    (hH : Y.IsFoldedData θ e e' D D' P glue) (hF : IsFolded (T := D.surface) P glue)
    (hf : IsCircleCollar X f r)
    (hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x) :
    (Y.sheetPart hf).toSheetPatch.Matches D D' := by
  obtain ⟨hnum, hcap, -, -, -, hglue⟩ := hH
  -- points over the rest are on no cap
  have hoff : ∀ z, ∀ x ∉ f '' equator, (D'.incl z).1 = Y.rest x → z ∉ P.openCaps := by
    intro z x hx hzx hz
    obtain ⟨l, c, p, ⟨hp, -⟩, rfl⟩ := mem_iUnion₂.1 hz
    obtain hl | hl : l = Fin.cast hnum.symm 0 ∨ l = Fin.cast hnum.symm 1 := by
      have := l.isLt
      rcases (show (l : ℕ) = 0 ∨ (l : ℕ) = 1 by omega) with h | h
      exacts [Or.inl (Fin.ext h), Or.inr (Fin.ext h)]
    all_goals subst hl
    · rw [(hcap c p hp).1] at hzx
      exact Y.rest_ne_cap hf hx hp hzx.symm
    · rw [(hcap c p hp).2] at hzx
      refine Y.rest_ne_cap hf hx (b := c) (p := (p.1, -p.2.1, p.2.2)) ⟨?_, hp.2⟩ hzx.symm
      show p.1 ^ 2 + (-p.2.1) ^ 2 + p.2.2 ^ 2 = 1
      rw [neg_sq]
      exact hp.1
  refine Y.sheetPart_matches hf hh fun b m' hm' hpt => ?_
  rw [(Y.bulk_old b).1] at hpt
  have hxb := hf.bulk_notMem b
  have hc : m'.pt ∉ P.centres := by
    rintro ⟨⟨l, c⟩, h⟩
    obtain hl | hl : l = Fin.cast hnum.symm 0 ∨ l = Fin.cast hnum.symm 1 := by
      have := l.isLt
      rcases (show (l : ℕ) = 0 ∨ (l : ℕ) = 1 by omega) with h | h
      exacts [Or.inl (Fin.ext h), Or.inr (Fin.ext h)]
    all_goals subst hl
    all_goals rw [← h] at hpt
    · rw [(hcap c _ (pole_mem_hemisphere c)).1] at hpt
      exact Y.rest_ne_cap hf hxb (pole_mem_hemisphere c) hpt.symm
    · rw [(hcap c _ (pole_mem_hemisphere c)).2] at hpt
      refine Y.rest_ne_cap hf hxb (b := c) ?_ hpt.symm
      simpa [pole] using pole_mem_hemisphere c
  obtain ⟨hclosed, m, hm, hmpt, -, -, hvec⟩ := hF.marks m' hm' hc
  obtain ⟨hgx, hgs⟩ := hglue m'.pt (hoff _ _ hxb hpt) _ hxb hpt
  refine ⟨m, hm, Prod.ext (hmpt ▸ hgx) ?_, 1, one_pos, ?_⟩
  · rw [hmpt]
    show (D.incl (glue m'.pt)).2 = (D'.incl m'.pt).2
    rw [← sign_mul_abs (D.incl (glue m'.pt)).2, ← sign_mul_abs (D'.incl m'.pt).2, hgs,
      ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, D.incl_level, D'.incl_level, hgx, hpt,
      hh _ hxb]
  rw [one_smul]
  -- the vectors
  set φ₁ := fun z => (D'.incl z).1
  set ψ₁ := fun z => (D.incl z).1
  have hRo : IsOpen (Y.rest '' (f '' equator)ᶜ) :=
    Y.restPart_target hf ▸ (Y.restPart hf).open_target
  have heq : φ₁ =ᶠ[𝓝 m'.pt] Y.rest ∘ (ψ₁ ∘ glue) := by
    filter_upwards [(hRo.preimage (continuous_fst.comp D'.incl.continuous)).mem_nhds
      (show φ₁ m'.pt ∈ Y.rest '' (f '' equator)ᶜ from ⟨_, hxb, hpt.symm⟩)] with z hz
    obtain ⟨x, hx, hzx⟩ := (show φ₁ z ∈ Y.rest '' (f '' equator)ᶜ from hz)
    show (D'.incl z).1 = Y.rest (D.incl (glue z)).1
    rw [(hglue z (hoff z x hx hzx.symm) x hx hzx.symm).1]
    exact hzx.symm
  have hg : MDifferentiableAt (𝓡 2) (𝓡 2) glue m'.pt :=
    (hF.smooth _ hclosed).1.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt (𝓡 2) (𝓡∂ 2) ψ₁ (glue m'.pt) :=
    (contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Y.rest (ψ₁ (glue m'.pt)) := by
    rw [show ψ₁ (glue m'.pt) = X.bulkPt b from hgx]
    exact (Y.rest_smooth _ hxb).1.mdifferentiableAt (by simp)
  have key : ∀ (s : D.surface.surface.carrier) (x : X.carrier)
      (u : EuclideanSpace ℝ (Fin 2)), s = glue m'.pt → x = ψ₁ (glue m'.pt) →
      u = (mfderiv (𝓡 2) (𝓡 2) glue m'.pt m'.vec : EuclideanSpace ℝ (Fin 2)) →
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (ψ₁ (glue m'.pt))
          (mfderiv (𝓡 2) (𝓡∂ 2) ψ₁ (glue m'.pt)
            (mfderiv (𝓡 2) (𝓡 2) glue m'.pt m'.vec)) : EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest x (mfderiv (𝓡 2) (𝓡∂ 2) ψ₁ s u) := by
    rintro _ _ _ rfl rfl rfl
    rfl
  refine Eq.trans ?_ (key m.pt (X.bulkPt b) m.vec hmpt hgx.symm hvec.symm)
  show (mfderiv (𝓡 2) (𝓡∂ 2) φ₁ m'.pt m'.vec : EuclideanSpace ℝ (Fin 2)) = _
  rw [heq.mfderiv_eq]
  exact (mfderiv_comp_apply m'.pt hr (hψ.comp m'.pt hg) m'.vec).trans
    (congrArg (fun u => mfderiv (𝓡∂ 2) (𝓡∂ 2) Y.rest (ψ₁ (glue m'.pt)) u)
      (mfderiv_comp_apply m'.pt hψ hg m'.vec))

/-- **Matched handle data over a cut circle**: the equation of `D` off the circle and its marks
over the bulk. -/
theorem CircleCut.exists_matched_handleData (hf : IsCircleCollar X f r)
    (Y : CircleCut X f r i j i' j' φ φ') (θ : 𝟭 C ≅ 𝟭 C) (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ)
    (D : Double X) :
    ∃ (D' : Double Y.sheet) (P : ArcPairs D'.surface) (glue : _),
      Y.IsFoldedData θ e e' D D' P glue ∧ IsFolded (T := D.surface) P glue ∧
        (∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x) ∧
        (Y.sheetPart hf).toSheetPatch.Matches D D' := by
  obtain ⟨E, hE⟩ := Y.exists_matchedDouble hf D (Double.nonempty Y.sheet).some
  obtain ⟨D', P, glue, hH, hF, heq⟩ := Y.exists_isFoldedData_height hf θ e e' D E
  have hh : ∀ x ∉ f '' equator, D'.height (Y.rest x) = D.height x := fun x hx => by
    rw [heq]
    exact hE x hx
  exact ⟨D', P, glue, hH, hF, hh, hH.matches hF hf hh⟩

end DefectTQFT.FRS

end
