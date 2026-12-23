/-
The end of a system of transfers at a neck.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.CutAction
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Ends
import Canon.Lemmas.BorderedFloer.Strips.Linear.System
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace

/-!
# The end of a level

A level of a broken curve is a system of transfers in which some charts are the strips at one end:
in the times `I` each of them sees only itself.  Reading their components, and gluing a family
supported on them, is an end of the sections of the level, and in the same way of its classes in
`L^p`.

## Main definitions

* `BorderedFloer.Strips.Gluing.neckMul`, `neckValueMul`: cut-offs on the neck.
* `BorderedFloer.Strips.Gluing.IsEndCharts`: the charts at the end.
* `BorderedFloer.Strips.Gluing.sectionEnd`, `valueEnd`: the two ends.
-/

open scoped ENNReal
open MeasureTheory Set FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ ι : Type*} [Fintype γ] [Fintype ι]

variable (γ) in
/-- Cut-offs on the sections of a neck with strips indexed by `γ`. -/
def neckMul {K : ℝ} (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) :
    slowFunctions →ₐ[ℝ] (γ → TR.StripSections d p) →L[ℝ] (γ → TR.StripSections d p) :=
  piMul γ (jetMul hW)

variable (γ d p) in
/-- Cut-offs on the classes in `L^p` of a neck. -/
def neckValueMul : slowFunctions →ₐ[ℝ] (γ → Lp (Fin d → ℂ) p (volume.restrict strip)) →L[ℝ]
    (γ → Lp (Fin d → ℂ) p (volume.restrict strip)) :=
  piMul γ (timeMul (volume.restrict strip) p (Fin d → ℂ))

omit [Fintype γ] [Fintype ι] in
/-- The representative of a section multiplied by a slow function. -/
theorem rep_jetMul {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (f : slowFunctions)
    (ξ : TR.StripSections d p) :
    EqOn (CR.rep (jetMul hW f ξ)) (fun x => (f : ℝ → ℝ) x.2 • CR.rep ξ x) strip := by
  refine CR.rep_eqOn _ ?_ ?_
  · exact (f.2.1.continuous.comp continuous_snd).continuousOn.smul (CR.continuousOn_rep ξ)
  · filter_upwards [coeFn_jetMul hW f ξ, CR.rep_ae_eq ξ] with x h₁ h₂
    rw [CR.jet, h₁, GLUA.cutField_apply]
    exact congrArg ((f : ℝ → ℝ) x.2 • ·) h₂

/-- For the matrix `M` the charts `ch` are the strips of a neck at the times in `I`: there each
sees only itself. -/
def IsEndCharts (M : ι → ι → Linear.Transfer d) (ch : γ ↪ ι) (I : Set ℝ) : Prop :=
  ∀ m, ∀ x ∈ strip, x.2 ∈ I →
    ((M (ch m) (ch m)).mult x = ContinuousLinearMap.id ℝ (Fin d → ℂ) ∧
      holoMap (M (ch m) (ch m)).map x = x) ∧
    ∀ i, i ≠ ch m → (M (ch m) i).mult x = 0

variable (S : Linear.GluingSystem ι d) (ch : γ ↪ ι)

/-- The family that is `w` on the charts at the end and zero elsewhere. -/
def extend (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : (γ → E) →L[ℝ] (ι → E) :=
  open Classical in
  ∑ m, (ContinuousLinearMap.single ℝ (fun _ : ι => E) (ch m)).comp (ContinuousLinearMap.proj m)

omit [Fintype ι] in
theorem extend_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : γ → E) (m : γ) :
    extend ch E w (ch m) = w m := by
  classical
  rw [extend, sum_apply, Finset.sum_apply, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm
    have : ch m ≠ ch m' := fun h => hm (ch.injective h).symm
    simp [this]
  · simp

variable {S ch} {I : Set ℝ}

/-- At the times of the end the glued family is the family supported there, for sections. -/
theorem cut_out_combine (hp : p ≠ ⊤) (hp2 : 2 < p) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hch : IsEndCharts S.glue ch I) {a : slowFunctions} (ha : a ∈ supportedIn I)
    (v : γ → TR.StripSections d p) :
    neckMul γ hW a (fun m => combine S.glue p (extend ch _ v) (ch m)) = neckMul γ hW a v := by
  funext m
  simp only [neckMul, piMul_apply]
  refine GLUB.eq_of_rep_eqOn hp2 hp fun x hx => ?_
  rw [rep_jetMul hW a _ hx, rep_jetMul hW a _ hx]
  by_cases hI : x.2 ∈ I
  · obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hch m x hx hI
    simp only [rep_combine hp _ _ _ hx]
    rw [Finset.sum_eq_single (ch m) (fun i _ hi => by simp [h₃ i hi]) (by simp), h₁, h₂,
      ContinuousLinearMap.id_apply, extend_apply]
  · simp [ha x.2 hI]

/-- At the times of the end the glued family is the family supported there, in `L^p`. -/
theorem cut_out_combineValue (hp : p ≠ ⊤) (hch : IsEndCharts S.glue ch I) {a : slowFunctions}
    (ha : a ∈ supportedIn I) (v : γ → Lp (Fin d → ℂ) p (volume.restrict strip)) :
    neckValueMul d p γ a (fun m => combineValue S.glue p (extend ch _ v) (ch m)) =
      neckValueMul d p γ a v := by
  funext m
  simp only [neckValueMul, piMul_apply]
  refine Lp.ext ?_
  filter_upwards [coeFn_timeMul a (combineValue S.glue p (extend ch _ v) (ch m)),
    coeFn_timeMul a (v m), coeFn_combineValue hp S.glue (extend ch _ v) (ch m),
    ae_restrict_mem CR.measurableSet_strip] with x h₁ h₂ h₃ hx
  rw [h₁, h₂, h₃]
  by_cases hI : x.2 ∈ I
  · obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hch m x hx hI
    rw [Finset.sum_eq_single (ch m) (fun i _ hi => by simp [k₃ i hi]) (by simp), k₁, k₂,
      ContinuousLinearMap.id_apply, extend_apply]
  · simp [ha x.2 hI]

/-- The end of the sections of a level: reading the components at the end, gluing a family
supported there. -/
def sectionEnd (hp : p ≠ ⊤) (hp2 : 2 < p) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hch : IsEndCharts S.glue ch I) :
    End (W := γ → TR.StripSections d p) (neckMul γ hW) (supportedIn I) (S.sections p) where
  out := (ContinuousLinearMap.pi fun m => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => TR.StripSections d p) (ch m)).comp (S.sections p).subtypeL
  inn := ((combine S.glue p).comp (extend ch _)).codRestrict (S.sections p) fun w =>
    LinearMap.mem_range.2 ⟨extend ch _ w, by simp⟩
  cut_out_inn a ha b _ w := cut_out_combine hp hp2 hW hch ha (neckMul γ hW b w) |>.trans
    (by rw [map_mul, mul_apply_eq_comp])

/-- The end of the classes in `L^p` of a level. -/
def valueEnd (hp : p ≠ ⊤) (hch : IsEndCharts S.glue ch I) :
    End (W := γ → Lp (Fin d → ℂ) p (volume.restrict strip)) (neckValueMul d p γ)
      (supportedIn I) (S.values p) where
  out := (ContinuousLinearMap.pi fun m => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => Lp (Fin d → ℂ) p (volume.restrict strip)) (ch m)).comp
    (S.values p).subtypeL
  inn := ((combineValue S.glue p).comp (extend ch _)).codRestrict (S.values p) fun w =>
    LinearMap.mem_range.2 ⟨extend ch _ w, by simp⟩
  cut_out_inn a ha b _ w := cut_out_combineValue hp hch ha (neckValueMul d p γ b w) |>.trans
    (by rw [map_mul, mul_apply_eq_comp])

end BorderedFloer.Strips.Gluing
