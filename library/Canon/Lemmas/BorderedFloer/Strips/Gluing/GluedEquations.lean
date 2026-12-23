/-
The equations and sections that a glued zero gives.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedCurve

/-!
# What a glued zero says

A glued zero of two levels solves the equation of each level in every chart outside its end, and
in the charts at its end wherever its weight on the neck is not zero.  Where both weights are not
zero the two levels, moved along the neck, are one section.  So the two levels together are one
solution on the glued surface.

## Main results

* `BorderedFloer.Strips.Gluing.End.mul_moved`: multiplications at a moved end.
* `BorderedFloer.Strips.Gluing.ae_eq_zero_of_mul_valueEnd`: what the vanishing of a weighted
  value says.
* `BorderedFloer.Strips.Gluing.IsGluedZero.ae_eq_zero`: the equations of the two levels.
* `BorderedFloer.Strips.Gluing.rep_eq_on_overlap`: the common section.
-/

open scoped ENNReal Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

section Abstract

variable {A : Type*} [CommRing A] [Algebra ℝ A] {W X : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ : A →ₐ[ℝ] W →L[ℝ] W}
  {U U' : Ideal A}

/-- Multiplying at a moved end is multiplying by the moved function. -/
theorem End.mul_moved (e : End ρ U X) {θ : A →ₐ[ℝ] A} {S : W ≃ₗᵢ[ℝ] W}
    {hS : ∀ a w, ρ a (S w) = S (ρ (θ a) w)} {hU : ∀ a ∈ U', θ a ∈ U} (a : A) (x : X) :
    (e.moved θ S hS hU).mul a x = e.mul (θ a) x := by
  rw [End.mul_apply, End.mul_apply, End.moved]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [hS, S.symm_apply_apply, map_sub θ, map_one]

/-- Moved, the two levels at the pregluing plus a glued increment have one product with the
product of the weights. -/
theorem cut_overlap_moved {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W} {S : ℝ → W ≃ₗᵢ[ℝ] W} (hρ : IsNeck ρ S) {r R : ℝ}
    (e : End ρ (supportedIn (Ici r)) X) (e' : End ρ (supportedIn (Iic (-r))) X')
    (hR : 2 * r ≤ R) (hpos : 0 < R) (c c' : W) {P g : X × X'}
    (hg : g ∈ gluedSpace (neckWeight R) (neckLeft R) (neckRight R) (hρ.leftEnd e hR)
      (hρ.rightEnd e' hR))
    (hP : P = pregluing (neckLeft R) (neckRight R) (hρ.leftEnd e hR) (hρ.rightEnd e' hR) (S R c)
      (S (-R) c')) :
    ρ (neckWeight R * (1 - neckWeight R)) (S R (c + e.out (P.1 + g.1))) =
      ρ (neckWeight R * (1 - neckWeight R)) (S (-R) (c' + e'.out (P.2 + g.2))) := by
  have key := cut_overlap_eq _ _ (isSplit_neck hpos) hg (S R c) (S (-R) c')
  rw [← hP] at key
  rw [(S R).map_add, (S (-R)).map_add]
  exact key

end Abstract

open Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Type*} [Fintype γ]
  {ι : Type*} [Fintype ι] {ch : γ ↪ ι} {I : Set ℝ} {S : GluingSystem ι d}

/-- The vanishing of a value weighted at its end: it vanishes in the charts outside the end and,
where the weight is not zero, in those at the end. -/
theorem ae_eq_zero_of_mul_valueEnd (hp : p ≠ ⊤) (hS : IsIsolatedCharts S.glue ch I)
    {f : slowFunctions} (hf : 1 - f ∈ supportedIn I) {v : S.values p}
    (hv : (valueEnd hp hS.1).mul f v = 0) :
    (∀ k ∉ range ch, (v : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) k = 0) ∧
      ∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, (f : ℝ → ℝ) x.2 ≠ 0 →
        (v : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) (ch m) x = 0 := by
  have h₀ : ∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I →
      neckValueMul d p γ (1 - f) (fun m => (v : ι → _) (ch m)) m x = 0 := fun m => by
    filter_upwards [coeFn_timeMul (1 - f) ((v : ι → Lp (Fin d → ℂ) p (volume.restrict strip))
      (ch m))] with x hx hI
    rw [neckValueMul, piMul_apply, hx, hf x.2 hI, zero_smul]
  have hv' := congrArg (fun w : S.values p => (w : ι → Lp (Fin d → ℂ) p (volume.restrict strip))) hv
  simp only [End.mul_apply, AddSubgroupClass.coe_sub, ZeroMemClass.coe_zero, sub_eq_zero] at hv'
  have hv'' : (v : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      extend ch _ (neckValueMul d p γ (1 - f) fun m => (v : ι → _) (ch m)) :=
    hv'.trans (combineValue_extend hp hS h₀)
  refine ⟨fun k hk => by rw [hv'', extend_apply_of_notMem _ hk], fun m => ?_⟩
  have hm := congrFun hv'' (ch m)
  rw [extend_apply, neckValueMul, piMul_apply] at hm
  filter_upwards [coeFn_timeMul (1 - f) ((v : ι → Lp (Fin d → ℂ) p (volume.restrict strip))
    (ch m))] with x hx hne
  rw [← hm, coe_one_sub, sub_smul, one_smul, eq_sub_iff_add_eq, add_eq_left] at hx
  exact (smul_eq_zero.1 hx).resolve_left hne

variable {ι' : Type*} [Fintype ι'] {ch' : γ ↪ ι'} {T : GluingSystem ι' d}
  {X X' F F' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {N : X → S.values p} {N' : X' → T.values p} {l : X →L[ℝ] F}
  {l' : X' →L[ℝ] F'}

/-- **The equations of a glued zero.**  Each level is solved outside its end and, at its end,
where its moved weight is not zero. -/
theorem IsGluedZero.ae_eq_zero (hp : p ≠ ⊤) {r₀ s : ℝ} (hS : IsIsolatedCharts S.glue ch (Ici r₀))
    (hT : IsIsolatedCharts T.glue ch' (Iic (-r₀))) (hs : 2 * r₀ ≤ s) (hpos : 0 < s)
    {P η : X × X'}
    (h : IsGluedZero (neckWeight s) (isNeck_neckValueMul.leftEnd (valueEnd hp hS.1) hs)
      (isNeck_neckValueMul.rightEnd (valueEnd hp hT.1) hs) N N' l l' P η) :
    ((∀ k ∉ range ch,
        (N (P.1 + η.1) : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) k = 0) ∧
      ∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
        (neckWeight s : ℝ → ℝ) (x.2 - s) ≠ 0 →
          (N (P.1 + η.1) : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) (ch m) x = 0) ∧
    ((∀ k ∉ range ch',
        (N' (P.2 + η.2) : ι' → Lp (Fin d → ℂ) p (volume.restrict strip)) k = 0) ∧
      ∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip,
        (neckWeight s : ℝ → ℝ) (x.2 + s) ≠ 1 →
          (N' (P.2 + η.2) : ι' → Lp (Fin d → ℂ) p (volume.restrict strip)) (ch' m) x = 0) := by
  obtain ⟨h₁, h₂, -, -⟩ := h
  rw [IsNeck.leftEnd, End.mul_moved] at h₁
  rw [IsNeck.rightEnd, End.mul_moved] at h₂
  have hsp := isSplit_neck hpos
  have k₁ := ae_eq_zero_of_mul_valueEnd hp hS (f := timeTranslate (-s) (neckWeight s))
    (by rw [← map_one (timeTranslate (-s)), ← map_sub]
        exact timeTranslate_mem_Ici hs _ hsp.compl_mem) h₁
  have k₂ := ae_eq_zero_of_mul_valueEnd hp hT (f := timeTranslate (-(-s)) (1 - neckWeight s))
    (by rw [← map_one (timeTranslate (-(-s))), ← map_sub, map_one, sub_sub_cancel]
        exact timeTranslate_mem_Iic hs _ hsp.mem) h₂
  refine ⟨⟨k₁.1, fun m => ?_⟩, k₂.1, fun m => ?_⟩
  · filter_upwards [k₁.2 m] with x hx hne
    exact hx (by rwa [coe_timeTranslate, ← sub_eq_add_neg])
  · filter_upwards [k₂.2 m] with x hx hne
    refine hx ?_
    rw [coe_timeTranslate, neg_neg, coe_one_sub, sub_ne_zero]
    exact hne.symm

/-- Two families of sections whose translates have one product with a cut-off agree, moved, where
it is not zero. -/
theorem rep_eq_of_cut_shift {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {a : slowFunctions}
    {c c' : ℝ} {w w' : γ → TR.StripSections d p}
    (h : neckMul γ hW a (piIsometry γ (hW.shiftEquiv c) w) =
      neckMul γ hW a (piIsometry γ (hW.shiftEquiv c') w'))
    (m : γ) {x : ℝ × ℝ} (hx : x ∈ strip) (ha : (a : ℝ → ℝ) x.2 ≠ 0) :
    CR.rep (w m) (GLUA.timeShift c x) = CR.rep (w' m) (GLUA.timeShift c' x) := by
  have hm := congrFun h m
  simp only [neckMul, piMul_apply, piIsometry_apply] at hm
  have key := congrArg (fun v : TR.StripSections d p => CR.rep v x) hm
  rw [rep_jetMul hW _ _ hx, rep_jetMul hW _ _ hx] at key
  rw [← rep_shift hW c _ hx, ← rep_shift hW c' _ hx]
  exact smul_right_injective (M := Fin d → ℂ) ha key

omit [Fintype ι] [Fintype ι'] in
/-- **The common section.**  Where both weights are not zero the two levels at the pregluing plus
a glued increment, moved along the neck, have one value. -/
theorem rep_eq_on_overlap {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {r₀ s : ℝ}
    (e : End (W := γ → TR.StripSections d p) (neckMul γ hW) (supportedIn (Ici r₀)) X)
    (e' : End (W := γ → TR.StripSections d p) (neckMul γ hW) (supportedIn (Iic (-r₀))) X')
    (hs : 2 * r₀ ≤ s) (hpos : 0 < s) (c c' : γ → TR.StripSections d p) {g : X × X'}
    (hg : g ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s)
      ((isNeck_neckMul hW).leftEnd e hs) ((isNeck_neckMul hW).rightEnd e' hs))
    {P : X × X'} (hP : P = pregluing (neckLeft s) (neckRight s) ((isNeck_neckMul hW).leftEnd e hs)
      ((isNeck_neckMul hW).rightEnd e' hs) (piIsometry γ (hW.shiftEquiv s) c)
      (piIsometry γ (hW.shiftEquiv (-s)) c'))
    (m : γ) {x : ℝ × ℝ} (hx : x ∈ strip) (h₀ : (neckWeight s : ℝ → ℝ) x.2 ≠ 0)
    (h₁ : (neckWeight s : ℝ → ℝ) x.2 ≠ 1) :
    CR.rep ((c + e.out (P.1 + g.1)) m) (GLUA.timeShift s x) =
      CR.rep ((c' + e'.out (P.2 + g.2)) m) (GLUA.timeShift (-s) x) := by
  exact rep_eq_of_cut_shift hW (cut_overlap_moved (isNeck_neckMul hW) e e' hs hpos c c' hg hP) m hx
    (mul_ne_zero h₀ (sub_ne_zero.2 h₁.symm))

end BorderedFloer.Strips.Gluing
