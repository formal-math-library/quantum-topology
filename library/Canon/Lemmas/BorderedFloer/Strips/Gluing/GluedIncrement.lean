/-
Increments of the levels that agree on the overlap are glued zeros near the pregluing.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedEquations
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Overlap

/-!
# Increments that agree on the overlap

Two levels with small increments that are one section of the neck on the overlap of the weights
and solve their weighted equations differ from the pregluing by a small increment of the glued
surface, up to insertions where their weights vanish.  So this is a glued zero, and it is the one
given by gluing.

## Main results

* `BorderedFloer.Strips.Gluing.exists_isSmallIncrement_norm`: small norms give small increments.
* `BorderedFloer.Strips.Gluing.isSmallIncrement_inn`: insertions of small sections are small.
* `BorderedFloer.Strips.Gluing.mul_gluedMap_add_inn`: insertions where a weight vanishes do not
  change the weighted equation.
* `BorderedFloer.Strips.Gluing.cut_shift_eq_of_rep`: agreement from the values on the overlap.
* `BorderedFloer.Strips.Gluing.level_add_inn`: a level moved by a small defect.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A bound of the values bounds the section as a bounded function. -/
theorem norm_stripEval_le (hp : 2 < p) (hp' : p ≠ ⊤) {ξ : TR.StripSections d p} {m : ℝ}
    (h : ∀ x, ‖CR.rep ξ x‖ ≤ m) : ‖TR.stripEval hp hp' ξ‖ ≤ m :=
  (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (h (0, 0)))).2 fun _ => h _

/-- Values of sums. -/
theorem norm_rep_add_le (hp : 2 < p) (hp' : p ≠ ⊤) {ξ η : TR.StripSections d p} {m m' : ℝ}
    (h : ∀ x, ‖CR.rep ξ x‖ ≤ m) (h' : ∀ x, ‖CR.rep η x‖ ≤ m') (x : ℝ × ℝ) :
    ‖CR.rep (ξ + η) x‖ ≤ m + m' := by
  refine (TR.norm_rep_le_stripEval hp hp' _ x).trans ?_
  rw [map_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_stripEval_le hp hp' h) (norm_stripEval_le hp hp' h'))

/-- Values of differences. -/
theorem norm_rep_sub_le (hp : 2 < p) (hp' : p ≠ ⊤) {ξ η : TR.StripSections d p} {m m' : ℝ}
    (h : ∀ x, ‖CR.rep ξ x‖ ≤ m) (h' : ∀ x, ‖CR.rep η x‖ ≤ m') (x : ℝ × ℝ) :
    ‖CR.rep (ξ - η) x‖ ≤ m + m' := by
  refine (TR.norm_rep_le_stripEval hp hp' _ x).trans ?_
  rw [map_sub]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_stripEval_le hp hp' h) (norm_stripEval_le hp hp' h'))

variable {γ ι : Type*} [Fintype γ] [Fintype ι] {ch : γ ↪ ι} {I : Set ℝ}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {r G : ι → ι → Transfer d} {S S' : GluingSystem ι d}

omit [Fintype γ] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
/-- Sums of small increments. -/
theorem IsSmallIncrement.add (hp : 2 < p) (hp' : p ≠ ⊤) {m m' : ℝ} {x y : Q × S.sections p}
    (hx : IsSmallIncrement ch r m x) (hy : IsSmallIncrement ch r m' y) :
    IsSmallIncrement ch r (m + m') (x + y) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add hx.1 hy.1), fun j t => ?_, fun k t => ?_⟩
  · rw [Prod.snd_add, Submodule.coe_add, map_add]
    exact norm_rep_add_le hp hp' (hx.2.1 j) (hy.2.1 j) t
  · exact norm_rep_add_le hp hp' (hx.2.2 k) (hy.2.2 k) t

omit [Fintype γ] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
/-- Differences of small increments. -/
theorem IsSmallIncrement.sub (hp : 2 < p) (hp' : p ≠ ⊤) {m m' : ℝ} {x y : Q × S.sections p}
    (hx : IsSmallIncrement ch r m x) (hy : IsSmallIncrement ch r m' y) :
    IsSmallIncrement ch r (m + m') (x - y) := by
  refine ⟨(norm_sub_le _ _).trans (add_le_add hx.1 hy.1), fun j t => ?_, fun k t => ?_⟩
  · rw [Prod.snd_sub, AddSubgroupClass.coe_sub, map_sub]
    exact norm_rep_sub_le hp hp' (hx.2.1 j) (hy.2.1 j) t
  · exact norm_rep_sub_le hp hp' (hx.2.2 k) (hy.2.2 k) t

omit [Fintype γ] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
variable (r ch) in
/-- A small norm makes an increment small. -/
theorem exists_isSmallIncrement_norm (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ C ≥ 0, ∀ x : Q × S.sections p, IsSmallIncrement ch r (C * ‖x‖) x := by
  set A : ℝ := ‖(TR.stripEval hp hp' : TR.StripSections d p →L[ℝ] _)‖
  set B : ℝ := ‖(combine r p : (ι → TR.StripSections d p) →L[ℝ] _)‖
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨1 + A * (B + 1), by positivity, fun x => ⟨?_, fun j t => ?_, fun k t => ?_⟩⟩
  · exact (norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _)
      (by linarith [mul_nonneg hA (add_nonneg hB zero_le_one)]))
  · calc ‖CR.rep (combine r p (x.2 : ι → TR.StripSections d p) j) t‖
        ≤ A * ‖combine r p (x.2 : ι → TR.StripSections d p) j‖ :=
          (TR.norm_rep_le_stripEval hp hp' _ t).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ A * (B * ‖x‖) := mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans
          (ContinuousLinearMap.le_of_opNorm_le_of_le _ le_rfl (norm_snd_le x))) hA
      _ ≤ (1 + A * (B + 1)) * ‖x‖ := by nlinarith [norm_nonneg x, mul_nonneg hA (norm_nonneg x)]
  · calc ‖CR.rep ((x.2 : ι → TR.StripSections d p) (ch k)) t‖
        ≤ A * ‖(x.2 : ι → TR.StripSections d p) (ch k)‖ :=
          (TR.norm_rep_le_stripEval hp hp' _ t).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ A * ‖x‖ := mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (x.2 : ι → TR.StripSections d p) (ch k)).trans (norm_snd_le x)) hA
      _ ≤ (1 + A * (B + 1)) * ‖x‖ := by
          nlinarith [norm_nonneg x, mul_nonneg (mul_nonneg hA hB) (norm_nonneg x)]

omit [Fintype γ] in
/-- Values of a section cut off by a function of absolute value at most one. -/
theorem norm_rep_neckMul_le {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {f : slowFunctions}
    (hf : ∀ t, |(f : ℝ → ℝ) t| ≤ 1) {w : γ → TR.StripSections d p} {k : γ} {m : ℝ}
    (hw : ∀ x, ‖CR.rep (w k) x‖ ≤ m) (x : ℝ × ℝ) : ‖CR.rep (neckMul γ hW f w k) x‖ ≤ m := by
  by_cases hx : x ∈ strip
  · rw [neckMul, piMul_apply, rep_jetMul hW f _ hx, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hw x)
  · rw [CR.rep_of_notMem _ hx, norm_zero]
    exact (norm_nonneg _).trans (hw x)

omit [FiniteDimensional ℝ Q] in
/-- **Insertions of small sections are small.** -/
theorem isSmallIncrement_inn (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hS : IsIsolatedCharts S.glue ch I) (hr : IsIsolatedCharts r ch I) {f : slowFunctions}
    (hf : f ∈ supportedIn I) (hf₁ : ∀ t, |(f : ℝ → ℝ) t| ≤ 1) {w : γ → TR.StripSections d p}
    {m : ℝ} (hm : 0 ≤ m) (hw : ∀ k x, ‖CR.rep (w k) x‖ ≤ m) :
    IsSmallIncrement ch r m (((sectionEnd hp' hp hW hS.1).withParam Q).inn (neckMul γ hW f w)) := by
  have hrep : ∀ k, ∀ x ∈ strip, x.2 ∉ I → CR.rep (neckMul γ hW f w k) x = 0 :=
    fun k x hx hxI => rep_neckMul_eq_zero hW hf w k hx hxI
  have hinn : ((((sectionEnd hp' hp hW hS.1).withParam Q).inn (neckMul γ hW f w)).2 :
      ι → TR.StripSections d p) = extend ch _ (neckMul γ hW f w) :=
    combine_extend hp hp' hS hrep
  refine ⟨le_of_eq_of_le (norm_zero (E := Q)) hm, fun j x => ?_, fun k x => ?_⟩
  · rw [hinn, combine_extend hp hp' hr hrep]
    by_cases hj : j ∈ range ch
    · obtain ⟨k, rfl⟩ := hj
      rw [extend_apply]
      exact norm_rep_neckMul_le hW hf₁ (hw k) x
    · rw [extend_apply_of_notMem _ hj]
      refine (TR.norm_rep_le_stripEval hp hp' _ x).trans ?_
      rw [map_zero, norm_zero]
      exact hm
  · rw [hinn, extend_apply]
    exact norm_rep_neckMul_le hW hf₁ (hw k) x

/-- Values of a translated section. -/
theorem norm_rep_shift_le {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (c : ℝ)
    {w : γ → TR.StripSections d p} {k : γ} {m : ℝ} (hw : ∀ x, ‖CR.rep (w k) x‖ ≤ m)
    (x : ℝ × ℝ) : ‖CR.rep (piIsometry γ (hW.shiftEquiv c) w k) x‖ ≤ m := by
  by_cases hx : x ∈ strip
  · rw [piIsometry_apply]
    exact (congrArg norm (rep_shift hW c (w k) hx)).trans_le (hw _)
  · rw [CR.rep_of_notMem _ hx, norm_zero]
    exact (norm_nonneg _).trans (hw x)

/-- Values of a section translated back. -/
theorem norm_rep_shift_symm_le {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (c : ℝ)
    {w : γ → TR.StripSections d p} {k : γ} {m : ℝ} (hw : ∀ x, ‖CR.rep (w k) x‖ ≤ m)
    (x : ℝ × ℝ) : ‖CR.rep ((piIsometry γ (hW.shiftEquiv c)).symm w k) x‖ ≤ m := by
  by_cases hx : x ∈ strip
  · have hy : GLUA.timeShift (-c) x ∈ strip := GLUA.timeShift_mem_strip_iff.2 hx
    have h := hw (GLUA.timeShift (-c) x)
    rw [← (piIsometry γ (hW.shiftEquiv c)).apply_symm_apply w, piIsometry_apply] at h
    change ‖CR.rep (hW.shift c _) _‖ ≤ m at h
    rwa [rep_shift hW c _ hy,
      show GLUA.timeShift c (GLUA.timeShift (-c) x) = x by simp [GLUA.timeShift]] at h
  · rw [CR.rep_of_notMem _ hx, norm_zero]
    exact (norm_nonneg _).trans (hw x)

/-- **Agreement from the values**: families of sections whose values on the times where `f` is
not zero agree, moved, have one product with `f`, moved. -/
theorem cut_shift_eq_of_rep (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {f : slowFunctions}
    {c c' : ℝ} {w w' : γ → TR.StripSections d p}
    (h : ∀ k, ∀ x ∈ strip, (f : ℝ → ℝ) x.2 ≠ 0 →
      CR.rep (w k) (GLUA.timeShift c x) = CR.rep (w' k) (GLUA.timeShift c' x)) :
    neckMul γ hW f (piIsometry γ (hW.shiftEquiv c) w) =
      neckMul γ hW f (piIsometry γ (hW.shiftEquiv c') w') := by
  funext k
  simp only [neckMul, piMul_apply, piIsometry_apply]
  refine GLUB.eq_of_rep_eqOn hp hp' fun x hx => ?_
  rw [rep_jetMul hW f _ hx, rep_jetMul hW f _ hx]
  by_cases hf : (f : ℝ → ℝ) x.2 = 0
  · simp [hf]
  · exact congrArg _ ((rep_shift hW c _ hx).trans ((h k x hx hf).trans (rep_shift hW c' _ hx).symm))

variable {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
  {a₀ : γ → TR.LeadCoeff d P₀} {b₀ : γ → TR.ZeroCoeff d P₀} {U₀ : Set P₀} {ρ₀ R₀ : γ → ℝ}
  {a : ι → TR.LeadCoeff d Q} {b : ι → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : ι → ℝ}

set_option maxSynthPendingDepth 3 in
/-- **Insertions where a weight vanishes** do not change the weighted equation of a level. -/
theorem mul_gluedMap_add_inn (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (hI : IsClosed I)
    (hI' : volume (frontier I) = 0)
    (hS : IsIsolatedCharts S.glue ch I) (hS' : IsIsolatedCharts S'.glue ch I)
    (hr : IsIsolatedCharts r ch I) (hG : IsIsolatedCharts G ch I)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ k, TR.IsSmoothStripCoeff U₀ (ρ₀ k) (R₀ k) (a₀ k) (b₀ k))
    (hend : ∀ k, ∀ x ∈ strip, x.2 ∈ I → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a (ch k) x (q, v) = a₀ k x (0, v) ∧ b (ch k) x (q, v) = b₀ k x (0, v))
    {z : Q × (ι → TR.StripSections d p)} {N : Q × S.sections p → S'.values p}
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    {f χ : slowFunctions} (hf : 1 - f ∈ supportedIn I) (hχ : χ ∈ supportedIn I)
    (hχf : χ * (1 - f) = 1 - f) {w : γ → TR.StripSections d p}
    (hw : neckMul γ hW f (neckMul γ hW (1 - f) w) = 0) {y : Q × S.sections p}
    (hy : z + (y.1, (y.2 : ι → TR.StripSections d p)) ∈ gluedDomain r U ρ)
    (hyc : (fun k => z.2 (ch k)) + (fun k => (y.2 : ι → TR.StripSections d p) (ch k)) ∈
      neckDomain U₀ ρ₀)
    (hO : z + (y.1, (y.2 : ι → TR.StripSections d p)) +
      ((((sectionEnd hp' hp hW hS.1).withParam Q).inn (neckMul γ hW (1 - f) w)).1,
      ((((sectionEnd hp' hp hW hS.1).withParam Q).inn (neckMul γ hW (1 - f) w)).2 :
        ι → TR.StripSections d p)) ∈ gluedDomain r U ρ)
    (hD : (fun k => z.2 (ch k)) + (fun k => (y.2 : ι → TR.StripSections d p) (ch k)) +
      neckMul γ hW (1 - f) w ∈ neckDomain U₀ ρ₀) :
    (valueEnd hp' hS'.1).mul f
        (N (y + ((sectionEnd hp' hp hW hS.1).withParam Q).inn (neckMul γ hW (1 - f) w))) =
      (valueEnd hp' hS'.1).mul f (N y) := by
  have hsplit : ∀ x : Q × S.sections p,
      z + ((y + x).1, ((y + x).2 : ι → TR.StripSections d p)) =
        z + (y.1, (y.2 : ι → TR.StripSections d p)) + (x.1, (x.2 : ι → TR.StripSections d p)) :=
    fun x => (add_assoc z (y.1, (y.2 : ι → TR.StripSections d p))
      (x.1, (x.2 : ι → TR.StripSections d p))).symm
  have hN' : ∀ x, (N (y + x) : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b ((z + (y.1, (y.2 : ι → TR.StripSections d p))) +
        (x.1, (x.2 : ι → TR.StripSections d p))) := fun x => by
    rw [hN, hsplit]
  have key := (isEndInsertion_gluedMap hp hp' hW hI hI' hS hS' hr hG h h₀ hend hy hyc
    (N := fun x => N (y + x)) hN').mul_apply_inn (isLocalEquation_neckEquation hp hp' hW h₀) hf hχ
      hχf hw hyc hD hO
  exact key.trans (congrArg _ (congrArg N (add_zero y)))

omit [Fintype ι] [Fintype γ] in
/-- A cut-off insertion at a moved end is one at the end, and vanishes there on the overlap. -/
theorem inn_moved_compl {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W}
    {U U' : Ideal slowFunctions} (e : End ρ U X) {T : W ≃ₗᵢ[ℝ] W}
    {θ : slowFunctions →ₐ[ℝ] slowFunctions}
    (hT : ∀ a w, ρ a (T w) = T (ρ (θ a) w)) (hU : ∀ a ∈ U', θ a ∈ U) {φ : slowFunctions} {w : W}
    (hw : ρ φ (ρ (1 - φ) w) = 0) :
    (e.moved θ T hT hU).inn (ρ (1 - φ) w) = e.inn (ρ (1 - θ φ) (T.symm w)) ∧
      ρ (θ φ) (ρ (1 - θ φ) (T.symm w)) = 0 := by
  have hθ : 1 - θ φ = θ (1 - φ) := by rw [map_sub, map_one]
  obtain ⟨w₁, rfl⟩ := T.surjective w
  rw [T.symm_apply_apply, hθ]
  refine ⟨inn_moved_cut e hT hU _ _, T.injective ?_⟩
  rw [← hT, ← hT, hw, map_zero]

omit [Fintype ι] [Fintype γ] in
/-- What holds of a cut-off insertion at an end holds of that at the moved end. -/
theorem moved_of_unmoved {W V X Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {ρ : slowFunctions →ₐ[ℝ] W →L[ℝ] W}
    {σ : slowFunctions →ₐ[ℝ] V →L[ℝ] V} {U U' : Ideal slowFunctions} (e : End ρ U X)
    (f : End σ U Z) {T : W ≃ₗᵢ[ℝ] W} {T' : V ≃ₗᵢ[ℝ] V} {θ : slowFunctions →ₐ[ℝ] slowFunctions}
    (hT : ∀ a w, ρ a (T w) = T (ρ (θ a) w)) (hT' : ∀ a v, σ a (T' v) = T' (σ (θ a) v))
    (hU : ∀ a ∈ U', θ a ∈ U) {φ : slowFunctions} {w : W} (hw : ρ φ (ρ (1 - φ) w) = 0) (N : X → Z)
    (small : X → Prop) {y : X}
    (h : small (y + e.inn (ρ (1 - θ φ) (T.symm w))) ∧
      f.mul (θ φ) (N (y + e.inn (ρ (1 - θ φ) (T.symm w)))) = f.mul (θ φ) (N y)) :
    small (y + (e.moved θ T hT hU).inn (ρ (1 - φ) w)) ∧
      (f.moved θ T' hT' hU).mul φ (N (y + (e.moved θ T hT hU).inn (ρ (1 - φ) w))) =
        (f.moved θ T' hT' hU).mul φ (N y) := by
  rw [(inn_moved_compl e hT hU hw).1, End.mul_moved, End.mul_moved]
  exact h

omit [FiniteDimensional ℝ Q] in
/-- The components at the end of an insertion. -/
theorem inn_withParam_apply (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hS : IsIsolatedCharts S.glue ch I) {f : slowFunctions} (hf : f ∈ supportedIn I)
    (w : γ → TR.StripSections d p) :
    (fun k => ((((sectionEnd hp' hp hW hS.1).withParam Q).inn (neckMul γ hW f w)).2 :
      ι → TR.StripSections d p) (ch k)) = neckMul γ hW f w :=
  funext fun k => (congrFun (combine_extend hp hp' hS
    fun k _ hx hxI => rep_neckMul_eq_zero hW hf w k hx hxI) (ch k)).trans (extend_apply _ _ _)

set_option maxSynthPendingDepth 3 in
omit [FiniteDimensional ℝ P₀] in
/-- Small increments stay in the domains of a level and of its end. -/
theorem exists_mem_of_small (hp : 2 < p) (hp' : p ≠ ⊤) (hU : IsOpen U) (hU₀ : IsOpen U₀)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    {z : Q × (ι → TR.StripSections d p)} (hz : z ∈ gluedDomain r U ρ)
    (hc : (fun k => z.2 (ch k)) ∈ neckDomain U₀ ρ₀) {N : Q × S.sections p → S'.values p}
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    {D : Q × S.sections p →L[ℝ] S'.values p}
    (hD : ∀ x, (D x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r G a b) z (x.1, (x.2 : ι → TR.StripSections d p))) :
    ∃ m₀ > 0, ∀ e : Q × S.sections p, IsSmallIncrement ch r m₀ e →
      z + (e.1, (e.2 : ι → TR.StripSections d p)) ∈ gluedDomain r U ρ ∧
        ((fun k => z.2 (ch k)) + fun k => (e.2 : ι → TR.StripSections d p) (ch k)) ∈
          neckDomain U₀ ρ₀ := by
  refine (exists_absorb_end (P₀ := P₀) hp hp' h hU hU₀ hz hc hN hD one_pos).elim fun m₀ hm₀ =>
    ⟨m₀, hm₀.1, fun e he => ?_⟩
  have key := hm₀.2.self_of_nhds e he
  rw [zero_add] at key
  exact ⟨key.1, key.2.1⟩

omit [Fintype γ] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] in
/-- A larger bound. -/
theorem IsSmallIncrement.mono {m m' : ℝ} {x : Q × S.sections p} (hx : IsSmallIncrement ch r m x)
    (h : m ≤ m') : IsSmallIncrement ch r m' x :=
  ⟨hx.1.trans h, fun j t => (hx.2.1 j t).trans h, fun k t => (hx.2.2 k t).trans h⟩

set_option maxSynthPendingDepth 3 in
/-- **A level moved by a small defect** that vanishes on the overlap stays small and keeps its
weighted equation. -/
theorem level_add_inn (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (hI : IsClosed I)
    (hI' : volume (frontier I) = 0) (hU₀o : IsOpen U₀) (hU : IsOpen U)
    (hS : IsIsolatedCharts S.glue ch I) (hS' : IsIsolatedCharts S'.glue ch I)
    (hr : IsIsolatedCharts r ch I) (hG : IsIsolatedCharts G ch I)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ k, TR.IsSmoothStripCoeff U₀ (ρ₀ k) (R₀ k) (a₀ k) (b₀ k))
    (hend : ∀ k, ∀ x ∈ strip, x.2 ∈ I → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a (ch k) x (q, v) = a₀ k x (0, v) ∧ b (ch k) x (q, v) = b₀ k x (0, v))
    {z : Q × (ι → TR.StripSections d p)} (hz : z ∈ gluedDomain r U ρ)
    (hc : (fun k => z.2 (ch k)) ∈ neckDomain U₀ ρ₀) {N : Q × S.sections p → S'.values p}
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    {D : Q × S.sections p →L[ℝ] S'.values p}
    (hD : ∀ x, (D x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r G a b) z (x.1, (x.2 : ι → TR.StripSections d p))) :
    ∃ m₀ > 0, ∀ (c : ℝ) (I' : Set ℝ)
      (hmove : ∀ f ∈ supportedIn I', timeTranslate (-c) f ∈ supportedIn I) (φ χ : slowFunctions),
      1 - φ ∈ supportedIn I' → χ ∈ supportedIn I' → χ * (1 - φ) = 1 - φ →
      (∀ t, |((1 - φ : slowFunctions) : ℝ → ℝ) t| ≤ 1) →
      ∀ (y : Q × S.sections p) (w : γ → TR.StripSections d p) (m : ℝ), 2 * m ≤ m₀ →
        IsSmallIncrement ch r m y → (∀ k x, ‖CR.rep (w k) x‖ ≤ m) →
        neckMul γ hW φ (neckMul γ hW (1 - φ) w) = 0 →
        IsSmallIncrement ch r (m + m) (y + (((sectionEnd hp' hp hW hS.1).withParam Q).moved
            (timeTranslate (-c)) (piIsometry γ (hW.shiftEquiv c))
            ((isNeck_neckMul hW).cut_shift c) hmove).inn (neckMul γ hW (1 - φ) w)) ∧
          ((valueEnd hp' hS'.1).moved (timeTranslate (-c))
              (piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ)))
              (isNeck_neckValueMul.cut_shift c) hmove).mul φ
            (N (y + (((sectionEnd hp' hp hW hS.1).withParam Q).moved
              (timeTranslate (-c)) (piIsometry γ (hW.shiftEquiv c))
              ((isNeck_neckMul hW).cut_shift c) hmove).inn (neckMul γ hW (1 - φ) w))) =
          ((valueEnd hp' hS'.1).moved (timeTranslate (-c))
              (piIsometry γ (GLUA.translationEquiv GLUA.isTimeInvariant_strip c (Fin d → ℂ)))
              (isNeck_neckValueMul.cut_shift c) hmove).mul φ (N y) := by
  refine (exists_mem_of_small hp hp' hU hU₀o h hz hc hN hD).elim fun m₀ hm₀ =>
    ⟨m₀, hm₀.1, fun c I' hmove φ χ hφ hχ hχφ hφ₁ y w m hm hy hw hwφ => ?_⟩
  have hnn : 0 ≤ m := (norm_nonneg _).trans hy.1
  have hw₁b : ∀ k x, ‖CR.rep ((piIsometry γ (hW.shiftEquiv c)).symm w k) x‖ ≤ m := fun k =>
    norm_rep_shift_symm_le hW c (hw k)
  have hθ : 1 - timeTranslate (-c) φ = timeTranslate (-c) (1 - φ) := by rw [map_sub, map_one]
  have hmoved := inn_moved_compl ((sectionEnd hp' hp hW hS.1).withParam Q)
    ((isNeck_neckMul hW).cut_shift c) hmove hwφ
  have hθ₁ : ∀ t, |((1 - timeTranslate (-c) φ : slowFunctions) : ℝ → ℝ) t| ≤ 1 := fun t => by
    rw [hθ, coe_timeTranslate]
    exact hφ₁ _
  have hθI : 1 - timeTranslate (-c) φ ∈ supportedIn I := hθ ▸ hmove _ hφ
  have he := isSmallIncrement_inn (Q := Q) hp hp' hW hS hr hθI hθ₁ hnn hw₁b
  have hye := hy.add hp hp' he
  have hy' := hm₀.2 y (hy.mono (by linarith))
  have hy'' := hm₀.2 _ (hye.mono (by linarith))
  refine moved_of_unmoved ((sectionEnd hp' hp hW hS.1).withParam Q) (valueEnd hp' hS'.1)
    ((isNeck_neckMul hW).cut_shift c) (isNeck_neckValueMul.cut_shift c) hmove hwφ N
    (IsSmallIncrement ch r (m + m)) ⟨hye, ?_⟩
  refine mul_gluedMap_add_inn hp hp' hW hI hI' hS hS' hr hG h h₀ hend hN hθI
    (hmove _ hχ) ?_ hmoved.2 hy'.1 hy'.2 ?_ ?_
  · rw [hθ, ← map_mul, hχφ]
  · exact (add_assoc z _ _).symm ▸ hy''.1
  · rw [← inn_withParam_apply (Q := Q) hp hp' hW hS hθI
      ((piIsometry γ (hW.shiftEquiv c)).symm w), add_assoc]
    exact hy''.2

end BorderedFloer.Strips.Gluing
