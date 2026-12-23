/-
The curve glued from two levels of systems of strips.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.EndLimit
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedLevel
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LongNeck

/-!
# Gluing two levels

Two systems of strips whose equations are, on their joined ends, the equation of one neck that
does not depend on time: if at two zeros the derivatives with their normalisations are
isomorphisms, then for every long neck the pregluing has exactly one increment with small
parameters and values that solves both levels and keeps both normalisations.

## Main results

* `BorderedFloer.Strips.Gluing.isEndLimit_gluedMap_top`, `isEndLimit_gluedMap_bot`: the limits.
* `BorderedFloer.Strips.Gluing.exists_absorb_end`: small increments stay near a level and its end.
* `BorderedFloer.Strips.Gluing.exists_glued_gluedMap`: existence and uniqueness.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : Type*} [Fintype γ]
  {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
  {U₀ : Set P₀} {ρ₀ R₀ : γ → ℝ}

variable {ι : Type*} [Fintype ι] {ch : γ ↪ ι} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q}
  {b : ι → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : ι → ℝ} {S S' : GluingSystem ι d}
  {z : Q × (ι → TR.StripSections d p)} {N : Q × S.sections p → S'.values p}
  {D : Q × S.sections p →L[ℝ] S'.values p}

variable (r ch) in
/-- The increments of a level with parameter, readings and components at the end bounded by
`m`. -/
def IsSmallIncrement (m : ℝ) (x : Q × S.sections p) : Prop :=
  ‖x.1‖ ≤ m ∧ (∀ j y, ‖CR.rep (combine r p (x.2 : ι → TR.StripSections d p) j) y‖ ≤ m) ∧
    ∀ k y, ‖CR.rep ((x.2 : ι → TR.StripSections d p) (ch k)) y‖ ≤ m

set_option maxSynthPendingDepth 3 in
omit [FiniteDimensional ℝ P₀] in
/-- Near zero a small increment stays in the domains of a level and of the neck and is absorbed
by the derivative. -/
theorem exists_absorb_end (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U) (hU₀ : IsOpen U₀)
    (hz : z ∈ gluedDomain r U ρ) (hc : (fun k => z.2 (ch k)) ∈ neckDomain U₀ ρ₀)
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    (hD : ∀ x, (D x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r G a b) z (x.1, (x.2 : ι → TR.StripSections d p)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ m > 0, ∀ᶠ x in 𝓝 (0 : Q × S.sections p), ∀ e, IsSmallIncrement ch r m e →
      z + ((x + e).1, ((x + e).2 : ι → TR.StripSections d p)) ∈ gluedDomain r U ρ ∧
        ((fun k => z.2 (ch k)) + fun k => ((x + e).2 : ι → TR.StripSections d p) (ch k)) ∈
            neckDomain U₀ ρ₀ ∧
          ‖N (x + e) - N x - D e‖ ≤ κ * ‖e‖ := by
  choose m₀ hm₀ hev using fun k => exists_mem_stripDomain_add (P := P₀) hp hp' hU₀ (hc k)
  obtain ⟨m₁, hm₁, hm₁k⟩ : ∃ m₁ > 0, ∀ k, m₁ ≤ m₀ k := by
    rcases isEmpty_or_nonempty γ with hγ | hγ
    · exact ⟨1, one_pos, hγ.elim⟩
    · obtain ⟨k₀, -, hk₀⟩ := Finset.univ.exists_min_image m₀ Finset.univ_nonempty
      exact ⟨m₀ k₀, hm₀ k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
  refine (exists_absorb_level hp hp' h hU hz hN hD hκ).elim fun m₂ hm₂ =>
    ⟨min m₁ m₂, lt_min hm₁ hm₂.1, ?_⟩
  have hread : ∀ k, Tendsto (fun x : Q × S.sections p =>
      ((0 : P₀), z.2 (ch k) + (x.2 : ι → TR.StripSections d p) (ch k))) (𝓝 0)
      (𝓝 ((0 : P₀), z.2 (ch k))) := fun k =>
    (continuous_const.prodMk (continuous_const.add ((continuous_apply (ch k)).comp
      (continuous_subtype_val.comp continuous_snd)))).tendsto' _ _
      (Prod.ext rfl (add_zero _))
  filter_upwards [hm₂.2, eventually_all.2 fun k => (hread k).eventually (hev k)] with x hx hxk e he
  have hxe := hx e (he.1.trans (min_le_right _ _))
    fun j y => (he.2.1 j y).trans (min_le_right _ _)
  refine ⟨hxe.1, fun k => ?_, hxe.2⟩
  have hk := hxk k ((0 : P₀), (e.2 : ι → TR.StripSections d p) (ch k))
    ((norm_zero (E := P₀)).trans_le (hm₁.le.trans (hm₁k k))) fun y =>
      (he.2.2 k y).trans ((min_le_left _ _).trans (hm₁k k))
  rwa [Prod.mk_add_mk, add_zero, add_assoc] at hk

variable {a₀ : γ → TR.LeadCoeff d P₀} {b₀ : γ → TR.ZeroCoeff d P₀}

omit [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀] in
/-- A section is in the domain of the neck when a translate is. -/
theorem mem_neckDomain_of_shift {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) {c : ℝ}
    {w : γ → TR.StripSections d p} (hw : piIsometry γ (hW.shiftEquiv c) w ∈ neckDomain U₀ ρ₀) :
    w ∈ neckDomain U₀ ρ₀ := by
  intro k
  obtain ⟨hU, s, hs, hb⟩ := hw k
  refine ⟨hU, s, hs, fun x => ?_⟩
  by_cases hx : x ∈ strip
  · have hy : GLUA.timeShift (-c) x ∈ strip := GLUA.timeShift_mem_strip_iff.2 hx
    have := hb (GLUA.timeShift (-c) x)
    change ‖CR.rep (hW.shift c (w k)) (GLUA.timeShift (-c) x)‖ ≤ s at this
    rwa [rep_shift hW c (w k) hy,
      show GLUA.timeShift c (GLUA.timeShift (-c) x) = x by simp [GLUA.timeShift]] at this
  · rw [CR.rep_of_notMem _ hx, norm_zero]
    exact (norm_nonneg _).trans (hb x)

set_option maxSynthPendingDepth 3 in
/-- The limit at an upper end of the derivative of a level. -/
theorem isEndLimit_gluedMap_top (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    {r₀ : ℝ} (hU : IsOpen U) (hU₀o : IsOpen U₀) (hU₀ : (0 : P₀) ∈ U₀)
    (hS : IsIsolatedCharts S.glue ch (Ici r₀)) (hS' : IsIsolatedCharts S'.glue ch (Ici r₀))
    (hr : IsIsolatedCharts r ch (Ici r₀)) (hG : IsIsolatedCharts G ch (Ici r₀))
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ k, TR.IsSmoothStripCoeff U₀ (ρ₀ k) (R₀ k) (a₀ k) (b₀ k))
    (hend : ∀ k, ∀ x ∈ strip, x.2 ∈ Ici r₀ → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a (ch k) x (q, v) = a₀ k x (0, v) ∧ b (ch k) x (q, v) = b₀ k x (0, v))
    (hz : z ∈ gluedDomain r U ρ) (hc : (fun k => z.2 (ch k)) ∈ neckDomain U₀ ρ₀)
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    (hD : HasFDerivAt N D 0) :
    IsEndLimit (W := γ → TR.StripSections d p)
      (V := γ → Lp (Fin d → ℂ) p (volume.restrict strip))
      ((sectionEnd hp' hp hW hS.1).withParam Q) (valueEnd hp' hS'.1)
      (fderiv ℝ (neckEquation a₀ b₀) 0) D Ici :=
  exists_endCutoff_top.elim fun _ hχ => hχ.elim fun _ hC =>
    isEndLimit_gluedMap hp hp' hW antitone_Ici (fun _ => isClosed_Ici)
      (fun t => (eventually_gt_atTop t).mono fun _ hs => notMem_Ici.2 hs) hC.1 hC.2.1 hC.2.2
      (by rw [frontier_Ici, Real.volume_singleton]) hU hU₀o hU₀ hS hS' hr hG h h₀ hend hz hc hN hD

set_option maxSynthPendingDepth 3 in
/-- The limit at a lower end of the derivative of a level. -/
theorem isEndLimit_gluedMap_bot (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    {r₀ : ℝ} (hU : IsOpen U) (hU₀o : IsOpen U₀) (hU₀ : (0 : P₀) ∈ U₀)
    (hS : IsIsolatedCharts S.glue ch (Iic (-r₀))) (hS' : IsIsolatedCharts S'.glue ch (Iic (-r₀)))
    (hr : IsIsolatedCharts r ch (Iic (-r₀))) (hG : IsIsolatedCharts G ch (Iic (-r₀)))
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ k, TR.IsSmoothStripCoeff U₀ (ρ₀ k) (R₀ k) (a₀ k) (b₀ k))
    (hend : ∀ k, ∀ x ∈ strip, x.2 ∈ Iic (-r₀) → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a (ch k) x (q, v) = a₀ k x (0, v) ∧ b (ch k) x (q, v) = b₀ k x (0, v))
    (hz : z ∈ gluedDomain r U ρ) (hc : (fun k => z.2 (ch k)) ∈ neckDomain U₀ ρ₀)
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    (hD : HasFDerivAt N D 0) :
    IsEndLimit (W := γ → TR.StripSections d p)
      (V := γ → Lp (Fin d → ℂ) p (volume.restrict strip))
      ((sectionEnd hp' hp hW hS.1).withParam Q) (valueEnd hp' hS'.1)
      (fderiv ℝ (neckEquation a₀ b₀) 0) D fun s => Iic (-s) :=
  exists_endCutoff_bot.elim fun _ hχ => hχ.elim fun _ hC =>
    isEndLimit_gluedMap hp hp' hW (far := fun s => Iic (-s))
      (fun _ _ hst => Iic_subset_Iic.2 (neg_le_neg hst)) (fun _ => isClosed_Iic)
      (fun t => (eventually_gt_atTop (-t)).mono fun _ hs => notMem_Iic.2 (neg_lt.1 hs))
      hC.1 hC.2.1 hC.2.2 (r₀ := r₀) (by rw [frontier_Iic, Real.volume_singleton]) hU hU₀o hU₀ hS
      hS' hr hG h h₀ hend hz hc hN hD

variable {ι' : Type*} [Fintype ι'] {ch' : γ ↪ ι'}
  {Q' : Type} [NormedAddCommGroup Q'] [NormedSpace ℝ Q']
  [FiniteDimensional ℝ Q'] {r' G' : ι' → ι' → Transfer d} {a' : ι' → TR.LeadCoeff d Q'}
  {b' : ι' → TR.ZeroCoeff d Q'} {U' : Set Q'} {ρ' R' : ι' → ℝ} {T T' : GluingSystem ι' d}
  {z' : Q' × (ι' → TR.StripSections d p)} {N' : Q' × T.sections p → T'.values p}
  {D' : Q' × T.sections p →L[ℝ] T'.values p}
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  {l : Q × S.sections p →L[ℝ] F} {l' : Q' × T.sections p →L[ℝ] F'}

set_option maxSynthPendingDepth 3 in
/-- **Gluing.**  Two regular zeros with normalisations are glued, for every long neck, to exactly
one common zero among the increments of their pregluing with small parameters and values. -/
theorem exists_glued_gluedMap (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    (hU₀o : IsOpen U₀) (hU₀ : (0 : P₀) ∈ U₀)
    (h₀ : ∀ k, TR.IsSmoothStripCoeff U₀ (ρ₀ k) (R₀ k) (a₀ k) (b₀ k))
    (hstat : ∀ k, ∀ x ∈ strip, ∀ c, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a₀ k (GLUA.timeShift c x) (0, v) = a₀ k x (0, v) ∧
      b₀ k (GLUA.timeShift c x) (0, v) = b₀ k x (0, v))
    {r₀ : ℝ} (hU : IsOpen U) (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (hS : IsIsolatedCharts S.glue ch (Ici r₀)) (hS' : IsIsolatedCharts S'.glue ch (Ici r₀))
    (hr : IsIsolatedCharts r ch (Ici r₀)) (hG : IsIsolatedCharts G ch (Ici r₀))
    (hend : ∀ k, ∀ x ∈ strip, x.2 ∈ Ici r₀ → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a (ch k) x (q, v) = a₀ k x (0, v) ∧ b (ch k) x (q, v) = b₀ k x (0, v))
    (hz : z ∈ gluedDomain r U ρ) (hc : (fun k => z.2 (ch k)) ∈ neckDomain U₀ ρ₀)
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z + (x.1, (x.2 : ι → TR.StripSections d p))))
    (hD : ∀ x, (D x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r G a b) z (x.1, (x.2 : ι → TR.StripSections d p)))
    (h0 : N 0 = 0) (e : (Q × S.sections p) ≃L[ℝ] S'.values p × F) (he : ∀ x, e x = (D x, l x))
    (hl : ∀ f ∈ supportedIn (Ici r₀), ∀ w, l (((sectionEnd hp' hp hW hS.1).withParam Q).inn
      (neckMul γ hW f w)) = 0)
    (hU' : IsOpen U') (h' : ∀ j, TR.IsSmoothStripCoeff U' (ρ' j) (R' j) (a' j) (b' j))
    (hT : IsIsolatedCharts T.glue ch' (Iic (-r₀))) (hT' : IsIsolatedCharts T'.glue ch' (Iic (-r₀)))
    (hr' : IsIsolatedCharts r' ch' (Iic (-r₀))) (hG' : IsIsolatedCharts G' ch' (Iic (-r₀)))
    (hend' : ∀ k, ∀ x ∈ strip, x.2 ∈ Iic (-r₀) → ∀ q ∈ U', ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ k),
      a' (ch' k) x (q, v) = a₀ k x (0, v) ∧ b' (ch' k) x (q, v) = b₀ k x (0, v))
    (hz' : z' ∈ gluedDomain r' U' ρ') (hc' : (fun k => z'.2 (ch' k)) ∈ neckDomain U₀ ρ₀)
    (hN' : ∀ x, (N' x : ι' → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r' G' a' b' (z' + (x.1, (x.2 : ι' → TR.StripSections d p))))
    (hD' : ∀ x, (D' x : ι' → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r' G' a' b') z' (x.1, (x.2 : ι' → TR.StripSections d p)))
    (h0' : N' 0 = 0) (e' : (Q' × T.sections p) ≃L[ℝ] T'.values p × F')
    (he' : ∀ x, e' x = (D' x, l' x))
    (hl' : ∀ f ∈ supportedIn (Iic (-r₀)), ∀ w, l' (((sectionEnd hp' hp hW hT.1).withParam Q').inn
      (neckMul γ hW f w)) = 0)
    {P : ℝ → (Q × S.sections p) × (Q' × T.sections p)}
    (hP : ∀ s (hs : 2 * r₀ ≤ s), P s = pregluing (neckLeft s) (neckRight s)
      ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
      ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs)
      (piIsometry γ (hW.shiftEquiv s) fun k => z.2 (ch k))
      (piIsometry γ (hW.shiftEquiv (-s)) fun k => z'.2 (ch' k))) :
    ∃ m > 0, ∀ δ > 0, ∃ s₀ : ℝ, ∀ s > s₀, ∀ (hs : 2 * r₀ ≤ s), 0 < s →
      ∃ η ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s)
          ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
          ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs),
        ‖η‖ ≤ δ ∧
        IsGluedZero (neckWeight s) (isNeck_neckValueMul.leftEnd (valueEnd hp' hS'.1) hs)
          (isNeck_neckValueMul.rightEnd (valueEnd hp' hT'.1) hs) N N' l l' (P s) η ∧
        ∀ ζ ∈ gluedSpace (neckWeight s) (neckLeft s) (neckRight s)
            ((isNeck_neckMul hW).leftEnd ((sectionEnd hp' hp hW hS.1).withParam Q) hs)
            ((isNeck_neckMul hW).rightEnd ((sectionEnd hp' hp hW hT.1).withParam Q') hs),
          IsSmallIncrement ch r m ζ.1 → IsSmallIncrement ch' r' m ζ.2 →
          IsGluedZero (neckWeight s) (isNeck_neckValueMul.leftEnd (valueEnd hp' hS'.1) hs)
            (isNeck_neckValueMul.rightEnd (valueEnd hp' hT'.1) hs) N N' l l' (P s) ζ →
          ζ = η := by
  have : CompleteSpace (S.sections p) := S.completeSpace_sections hp hp'
  have : CompleteSpace (T.sections p) := T.completeSpace_sections hp hp'
  have : CompleteSpace (S'.values p) := S'.completeSpace_values hp'
  have : CompleteSpace (T'.values p) := T'.completeSpace_values hp'
  have hd := hasStrictFDerivAt_level hp hp' h hU hz hN hD
  have hd' := hasStrictFDerivAt_level hp hp' h' hU' hz' hN' hD'
  have hlim := isEndLimit_gluedMap_top hp hp' hW hU hU₀o hU₀ hS hS' hr hG h h₀ hend hz hc hN
    hd.hasFDerivAt
  have hlim' := isEndLimit_gluedMap_bot hp hp' hW hU' hU₀o hU₀ hT hT' hr' hG' h' h₀ hend' hz' hc'
    hN' hd'.hasFDerivAt
  have hO := isOpen_neckDomain (γ := γ) (ρ₀ := ρ₀) hp hp' hU₀o (d := d) (p := p)
  have hP₀ : Tendsto P atTop (𝓝 0) := tendsto_pregluing hW hp' _ _ _ _ hP
  refine (exists_glued_curve (isNeck_neckMul hW) isNeck_neckValueMul
    (fun c w => fderiv_neckEquation_shift hp hp' hU₀o hU₀ hW h₀ hstat c w)
    ((sectionEnd hp' hp hW hS.1).withParam Q) ((sectionEnd hp' hp hW hT.1).withParam Q')
    (valueEnd hp' hS'.1) (valueEnd hp' hT'.1) e e' he he' hlim hlim' hl hl' hd hd' h0 h0'
    (isLocalEquation_neckEquation hp hp' hW h₀)
    (fun c w hw => ⟨shift_mem_neckDomain hW c hw, neckEquation_shift hp hp' hW h₀ hstat c hw⟩)
    (fun c w hw => mem_neckDomain_of_shift hW hw) ?_ ?_
    (isLevelEquation_gluedMap hp hp' hW hS.1 hS'.1 hr.1 hG.1 h h₀ hend z hN)
    (isLevelEquation_gluedMap hp hp' hW hT.1 hT'.1 hr'.1 hG'.1 h' h₀ hend' z' hN')
    (hO.mem_nhds hc) (hO.mem_nhds hc') hP₀ hP).elim fun κ hκ => ?_
  · exact ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).const_add
      z).continuousAt.preimage_mem_nhds ((isOpen_gluedDomain hp hp' r hU ρ).mem_nhds
        ((add_zero z).symm ▸ hz))
  · exact ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).const_add
      z').continuousAt.preimage_mem_nhds ((isOpen_gluedDomain hp hp' r' hU' ρ').mem_nhds
        ((add_zero z').symm ▸ hz'))
  refine (exists_absorb_end hp hp' h hU hU₀o hz hc hN hD hκ.1).elim fun m hm =>
    (exists_absorb_end hp hp' h' hU' hU₀o hz' hc' hN' hD' hκ.1).elim fun m' hm' =>
      ⟨min m m', lt_min hm.1 hm'.1, fun δ hδ => ?_⟩
  refine (hκ.2 δ hδ).elim fun s₁ hs₁ => (eventually_atTop.1
    ((((continuous_fst.tendsto' 0 0 rfl).comp hP₀).eventually hm.2).and
      (((continuous_snd.tendsto' 0 0 rfl).comp hP₀).eventually hm'.2))).elim fun s₂ hs₂ =>
    ⟨max s₁ s₂, fun s hs hs' hpos => ?_⟩
  refine (hs₁ s ((le_max_left _ _).trans_lt hs) hs' hpos).imp fun η hη =>
    ⟨hη.1, hη.2.1, hη.2.2.1, fun ζ hζ hsmall hsmall' hsol => ?_⟩
  have hx := (hs₂ s ((le_max_right _ _).trans hs.le)).1 ζ.1 ⟨hsmall.1.trans (min_le_left _ _),
    fun j y => (hsmall.2.1 j y).trans (min_le_left _ _),
    fun j y => (hsmall.2.2 j y).trans (min_le_left _ _)⟩
  have hx' := (hs₂ s ((le_max_right _ _).trans hs.le)).2 ζ.2
    ⟨hsmall'.1.trans (min_le_right _ _),
      fun j y => (hsmall'.2.1 j y).trans (min_le_right _ _),
      fun j y => (hsmall'.2.2 j y).trans (min_le_right _ _)⟩
  exact hη.2.2.2 ζ hζ hx.1 hx'.1 hx.2.1 hx'.2.1 hsol (max_le
    (hx.2.2.trans (mul_le_mul_of_nonneg_left (norm_fst_le ζ) hκ.1.le))
    (hx'.2.2.trans (mul_le_mul_of_nonneg_left (norm_snd_le ζ) hκ.1.le)))

end BorderedFloer.Strips.Gluing
