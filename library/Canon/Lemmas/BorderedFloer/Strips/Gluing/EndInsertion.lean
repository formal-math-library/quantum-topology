/-
Insertions at an end under the glued equation of a level.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.EndDerivative
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LevelEquation
import Canon.Lemmas.BorderedFloer.Strips.Gluing.Tail

/-!
# Insertions at an end

When far along an end no other chart of a level sees the charts of the end, a family supported
there is fixed by the matrices of the level.  So inserting it changes the glued equation by the
change of the equation of the neck.

## Main definitions

* `BorderedFloer.Strips.Gluing.IsIsolatedCharts`: the condition on a matrix.

## Main results

* `BorderedFloer.Strips.Gluing.isEndInsertion_gluedMap`: insertions under the glued equation.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ ι : Type*} [Fintype γ] [Fintype ι] {ch : γ ↪ ι}
  {I : Set ℝ}

/-- For the matrix `M` the charts `ch` are strips of a neck at the times in `I`, and there no
other point of any chart sees them. -/
def IsIsolatedCharts (M : ι → ι → Transfer d) (ch : γ ↪ ι) (I : Set ℝ) : Prop :=
  IsEndCharts M ch I ∧ ∀ m i, ∀ x ∈ strip, (i ≠ ch m ∨ x.2 ∉ I) →
    (holoMap (M i (ch m)).map x).2 ∈ I → (M i (ch m)).mult x = 0

omit [Fintype γ] [Fintype ι] in
/-- The charts outside the end carry the zero part of an extended family. -/
theorem extend_apply_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype γ]
    (w : γ → E) {i : ι} (hi : i ∉ range ch) : extend ch E w i = 0 := by
  classical
  rw [extend, sum_apply, Finset.sum_apply]
  exact Finset.sum_eq_zero fun m _ => by
    have : i ≠ ch m := fun h => hi ⟨m, h.symm⟩
    simp [this]

/-- Values on the charts of an end that vanish outside its times are fixed by an isolated
matrix. -/
theorem sum_mult_extend {M : ι → ι → Transfer d} (hM : IsIsolatedCharts M ch I)
    {v : ι → ℝ × ℝ → Fin d → ℂ} (k : ι) {x : ℝ × ℝ} (hx : x ∈ strip)
    (hout : ∀ i ∉ range ch, (M k i).mult x (v i (holoMap (M k i).map x)) = 0)
    (hoff : ∀ m, (holoMap (M k (ch m)).map x).2 ∉ I →
      (M k (ch m)).mult x (v (ch m) (holoMap (M k (ch m)).map x)) = 0)
    (hself : x.2 ∉ I → v k x = 0) (hzero : k ∉ range ch → v k x = 0) :
    ∑ i, (M k i).mult x (v i (holoMap (M k i).map x)) = v k x := by
  classical
  obtain ⟨hend, hiso⟩ := hM
  by_cases hk : k ∈ range ch ∧ x.2 ∈ I
  · obtain ⟨⟨m, rfl⟩, hI⟩ := hk
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hend m x hx hI
    rw [Finset.sum_eq_single (ch m) (fun i _ hi => by simp [h₃ i hi]) (by simp), h₁, h₂,
      ContinuousLinearMap.id_apply]
  · have hv : v k x = 0 := by
      by_cases hkr : k ∈ range ch
      · exact hself fun h => hk ⟨hkr, h⟩
      · exact hzero hkr
    rw [hv]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ range ch
    · obtain ⟨m, rfl⟩ := hi
      by_cases hT : (holoMap (M k (ch m)).map x).2 ∈ I
      · rw [hiso m k x hx ?_ hT, zero_apply]
        exact or_iff_not_imp_left.2 fun h => fun hI => hk ⟨⟨m, (not_not.1 h).symm⟩, hI⟩
      · exact hoff m hT
    · exact hout i hi

/-- An isolated matrix fixes the sections supported at the end. -/
theorem combine_extend (hp2 : 2 < p) (hp : p ≠ ⊤) {M : ι → ι → Transfer d}
    (hM : IsIsolatedCharts M ch I) {v : γ → TR.StripSections d p}
    (hv : ∀ m, ∀ x ∈ strip, x.2 ∉ I → CR.rep (v m) x = 0) :
    combine M p (extend ch _ v) = extend ch _ v := by
  funext k
  refine GLUB.eq_of_rep_eqOn hp2 hp fun x hx => ?_
  rw [rep_combine hp _ _ _ hx]
  refine sum_mult_extend hM (v := fun i => CR.rep (extend ch _ v i)) k hx (fun i hi => ?_)
    (fun m hm => ?_) (fun hI => ?_) fun hk => ?_
  · rw [extend_apply_of_notMem v hi, map_zero, Pi.zero_apply, map_zero]
  · by_cases hg : x ∈ tsupport (M k (ch m)).mult
    · rw [extend_apply, hv m _ ((M k (ch m)).holoMap_mem_strip hx hg) hm, map_zero]
    · rw [image_eq_zero_of_notMem_tsupport hg, zero_apply]
  · by_cases hk : k ∈ range ch
    · obtain ⟨m, rfl⟩ := hk
      rw [extend_apply]
      exact hv m x hx hI
    · simp [extend_apply_of_notMem v hk]
  · simp [extend_apply_of_notMem v hk]

/-- An isolated matrix fixes the classes supported at the end. -/
theorem combineValue_extend (hp : p ≠ ⊤) {M : ι → ι → Transfer d}
    (hM : IsIsolatedCharts M ch I) {y : γ → Lp (Fin d → ℂ) p (volume.restrict strip)}
    (hy : ∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I → y m x = 0) :
    combineValue M p (extend ch _ y) = extend ch _ y := by
  classical
  funext k
  refine Lp.ext ?_
  set v : ι → ℝ × ℝ → Fin d → ℂ := fun i x =>
    if i ∈ range ch ∧ x.2 ∈ I then extend ch (Lp (Fin d → ℂ) p (volume.restrict strip)) y i x
    else 0 with hvdef
  have hv : ∀ i, ⇑(extend ch _ y i) =ᵐ[volume.restrict strip] v i := fun i => by
    by_cases hi : i ∈ range ch
    · obtain ⟨m, rfl⟩ := hi
      filter_upwards [hy m] with x hx
      by_cases hI : x.2 ∈ I
      · simp [hvdef, hI]
      · simp [hvdef, hI, extend_apply, hx hI]
    · rw [extend_apply_of_notMem y hi]
      filter_upwards [Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)] with x hx
      rw [hx, Pi.zero_apply, hvdef]
      simp [hi]
  filter_upwards [coeFn_combineValue hp M (extend ch _ y) k,
    ae_all_iff.2 fun i => (M k i).ae_mult_comp (hv i), hv k, CR.ae_mem_strip] with x h₁ h₂ h₃ hx
  rw [h₁, h₃, Finset.sum_congr rfl fun i _ => h₂ i]
  refine sum_mult_extend hM k hx (fun i hi => ?_) (fun m hm => ?_) (fun hI => ?_) fun hk => ?_
  · simp only [hvdef]
    rw [if_neg fun h => hi h.1, map_zero]
  · simp [hvdef, hm]
  · simp [hvdef, hI]
  · simp only [hvdef]
    rw [if_neg fun h => hk h.1]

omit [Fintype γ] in
/-- The jets of a section cut off at an end vanish beyond its times. -/
theorem ae_jet_neckMul_eq_zero {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (hI : IsClosed I)
    {f : slowFunctions} (hf : f ∈ supportedIn I) (w : γ → TR.StripSections d p) (m : γ) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I →
      CR.jet (neckMul γ hW f w m) x = 0 := by
  filter_upwards [jet_neckMul hW f w m] with x hx hxI
  rw [hx, GLUA.cutField_apply, hf _ hxI, deriv_eq_zero_of_mem_supportedIn hI hf hxI]
  simp

omit [Fintype γ] in
/-- The representative of a section cut off at an end vanishes beyond its times. -/
theorem rep_neckMul_eq_zero {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K)
    {f : slowFunctions} (hf : f ∈ supportedIn I) (w : γ → TR.StripSections d p) (m : γ)
    {x : ℝ × ℝ} (hx : x ∈ strip) (hxI : x.2 ∉ I) : CR.rep (neckMul γ hW f w m) x = 0 := by
  simp only [neckMul, piMul_apply]
  exact (rep_jetMul hW f (w m) hx).trans (by simp [hf _ hxI])

/-- Null sets of times are null on the strip. -/
theorem ae_snd_notMem {s : Set ℝ} (hs : volume s = 0) :
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ s := by
  exact ae_restrict_of_ae
    (Measure.quasiMeasurePreserving_snd.ae (measure_eq_zero_iff_ae_notMem.1 hs))

variable {P₀ : Type} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]
  {a₀ : γ → TR.LeadCoeff d P₀} {b₀ : γ → TR.ZeroCoeff d P₀} {U₀ : Set P₀} {ρ₀ R₀ : γ → ℝ}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q} {b : ι → TR.ZeroCoeff d Q}
  {U : Set Q} {ρ R : ι → ℝ} {S S' : GluingSystem ι d}

omit [Fintype γ] in
/-- At a chart of the end the equations of the strip change as that of the neck. -/
theorem ae_stripMap_sub_end (hp2 : 2 < p) (hp : p ≠ ⊤) (hI : IsClosed I)
    (hI' : volume (frontier I) = 0) (hr : IsEndCharts r ch I)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hend : ∀ m, ∀ x ∈ strip, x.2 ∈ I → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a (ch m) x (q, v) = a₀ m x (0, v) ∧ b (ch m) x (q, v) = b₀ m x (0, v))
    {z : Q × (ι → TR.StripSections d p)} (hz : z ∈ gluedDomain r U ρ)
    {v : γ → TR.StripSections d p}
    (hzc : (fun m => z.2 (ch m)) ∈ neckDomain U₀ ρ₀)
    (hzv : (fun m => z.2 (ch m)) + v ∈ neckDomain U₀ ρ₀) (m : γ)
    (hz' : (z.1, combine r p z.2 (ch m) + v m) ∈ TR.stripDomain U (ρ (ch m)))
    (hv : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I → CR.jet (v m) x = 0) :
    (TR.stripMap (a (ch m)) (b (ch m)) (z.1, combine r p z.2 (ch m) + v m) -
        TR.stripMap (a (ch m)) (b (ch m)) (readAt r (ch m) z) =
      neckEquation a₀ b₀ ((fun m => z.2 (ch m)) + v) m -
        neckEquation a₀ b₀ (fun m => z.2 (ch m)) m) ∧
    ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I →
      (neckEquation a₀ b₀ ((fun m => z.2 (ch m)) + v) m -
        neckEquation a₀ b₀ (fun m => z.2 (ch m)) m) x = 0 := by
  obtain ⟨-, r₀, hr₀, hb₀⟩ := hzc m
  obtain ⟨-, r₁, hr₁, hb₁⟩ := hzv m
  set zc : γ → TR.StripSections d p := fun m => z.2 (ch m)
  have hR := (Lp.coeFn_sub (neckEquation a₀ b₀ (zc + v) m) (neckEquation a₀ b₀ zc m)).trans
    ((neckEquation_ae hp2 hp h₀ hzv m).sub (neckEquation_ae hp2 hp h₀ hzc m))
  have hoff : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I →
      (neckEquation a₀ b₀ (zc + v) m - neckEquation a₀ b₀ zc m) x = 0 := by
    filter_upwards [hR, hv, Lp.coeFn_add (CR.jet (zc m)) (CR.jet (v m))] with x hx hx' hadd hI
    rw [hx, Pi.sub_apply,
      show CR.jet ((zc + v) m) x = CR.jet (zc m) x + CR.jet (v m) x from hadd, hx' hI, add_zero,
      sub_self]
  refine ⟨Lp.ext ?_, hoff⟩
  filter_upwards [(Lp.coeFn_sub (TR.stripMap (a (ch m)) (b (ch m))
      (z.1, combine r p z.2 (ch m) + v m))
      (TR.stripMap (a (ch m)) (b (ch m)) (readAt r (ch m) z))).trans
        (((h (ch m)).stripMap_ae hp2 hp hz').sub ((h (ch m)).stripMap_ae hp2 hp (hz.2 (ch m)))),
    hR, hoff, hv, ae_jet_combine_end hp hr z.2 m, ae_snd_notMem hI',
    Lp.coeFn_add (CR.jet (combine r p z.2 (ch m))) (CR.jet (v m)),
    Lp.coeFn_add (CR.jet (zc m)) (CR.jet (v m)), CR.rep_ae_eq (zc m), CR.rep_ae_eq ((zc + v) m),
    CR.ae_mem_strip] with x e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ hx
  rw [e₁, Pi.sub_apply]
  simp only [readAt_apply]
  rw [show CR.jet (combine r p z.2 (ch m) + v m) x =
    CR.jet (combine r p z.2 (ch m)) x + CR.jet (v m) x from e₇]
  by_cases hxI : x.2 ∈ I
  · have hint : x.2 ∈ interior I := by
      by_contra hni
      exact e₆ (by rw [hI.frontier_eq]; exact ⟨hxI, hni⟩)
    have h₀' := mem_ball_zero_iff.2 ((congrArg norm e₉).trans_lt ((hb₀ x).trans_lt hr₀))
    have h₁' := mem_ball_zero_iff.2 ((congrArg norm e₁₀).trans_lt ((hb₁ x).trans_lt hr₁))
    have e₈' : CR.jet ((zc + v) m) x = CR.jet (zc m) x + CR.jet (v m) x := e₈
    rw [e₈'] at h₁'
    rw [e₂, Pi.sub_apply, e₅ hint, e₈']
    obtain ⟨hA, hB⟩ := hend m x hx hxI z.1 hz.1 _ h₁'
    obtain ⟨hA₀, hB₀⟩ := hend m x hx hxI z.1 hz.1 _ h₀'
    simp only [TR.jetExpr, zc, hA, hB, hA₀, hB₀]
  · rw [e₃ hxI, e₄ hxI, add_zero, sub_self]

omit [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀] [FiniteDimensional ℝ Q] in
/-- A family supported at an end is read by an isolated matrix as itself. -/
theorem readAt_add_extend (hp2 : 2 < p) (hp : p ≠ ⊤) (hr : IsIsolatedCharts r ch I)
    (z₀ : Q × (ι → TR.StripSections d p)) {v : γ → TR.StripSections d p}
    (hrep : ∀ m, ∀ x ∈ strip, x.2 ∉ I → CR.rep (v m) x = 0) (j : ι) :
    readAt r j (z₀ + ((0 : Q), extend ch _ v)) =
      (z₀.1, combine r p z₀.2 j + extend ch _ v j) := by
  have h := combine_extend hp2 hp hr hrep
  refine Prod.ext (add_zero _) ?_
  show combine r p (z₀.2 + extend ch _ v) j = _
  rw [ContinuousLinearMap.map_add, h]
  rfl

omit [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀] [FiniteDimensional ℝ Q] in
/-- A family supported at an end changes the glued equation only there, by the change of the
equations of those strips. -/
theorem gluedMap_add_extend (hp2 : 2 < p) (hp : p ≠ ⊤) (hr : IsIsolatedCharts r ch I)
    (hG : IsIsolatedCharts G ch I) (z₀ : Q × (ι → TR.StripSections d p))
    {v : γ → TR.StripSections d p} (hrep : ∀ m, ∀ x ∈ strip, x.2 ∉ I → CR.rep (v m) x = 0)
    {y : γ → Lp (Fin d → ℂ) p (volume.restrict strip)}
    (hy : ∀ m, TR.stripMap (a (ch m)) (b (ch m)) (z₀.1, combine r p z₀.2 (ch m) + v m) -
      TR.stripMap (a (ch m)) (b (ch m)) (readAt r (ch m) z₀) = y m)
    (hoff : ∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I → y m x = 0) :
    Strips.gluedMap r G a b (z₀ + ((0 : Q), extend ch _ v)) =
      Strips.gluedMap r G a b z₀ + extend ch _ y := by
  have hread := readAt_add_extend hp2 hp hr z₀ hrep
  have hdiff : ∀ j, TR.stripMap (a j) (b j) (readAt r j (z₀ + ((0 : Q), extend ch _ v))) =
      TR.stripMap (a j) (b j) (readAt r j z₀) + extend ch _ y j := fun j => by
    rw [hread]
    by_cases hj : j ∈ range ch
    · obtain ⟨m, rfl⟩ := hj
      rw [extend_apply, extend_apply, ← hy m, add_sub_cancel]
    · rw [extend_apply_of_notMem v hj, extend_apply_of_notMem y hj, add_zero, add_zero,
        readAt_apply]
  refine (congrArg (combineValue G p) (funext hdiff)).trans ?_
  refine (map_add (combineValue G p) (fun j => TR.stripMap (a j) (b j) (readAt r j z₀))
    (extend ch _ y)).trans ?_
  rw [combineValue_extend hp hG hoff]
  rfl

/-- At an end the glued equation changes by the change of the equation of the neck, for one
increment. -/
theorem gluedMap_add_end (hp2 : 2 < p) (hp : p ≠ ⊤) (hI : IsClosed I)
    (hI' : volume (frontier I) = 0) (hr : IsIsolatedCharts r ch I) (hG : IsIsolatedCharts G ch I)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hend : ∀ m, ∀ x ∈ strip, x.2 ∈ I → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a (ch m) x (q, v) = a₀ m x (0, v) ∧ b (ch m) x (q, v) = b₀ m x (0, v))
    {z₀ : Q × (ι → TR.StripSections d p)} (hz₀ : z₀ ∈ gluedDomain r U ρ)
    (hc₀ : (fun m => z₀.2 (ch m)) ∈ neckDomain U₀ ρ₀) {v : γ → TR.StripSections d p}
    (hD : (fun m => z₀.2 (ch m)) + v ∈ neckDomain U₀ ρ₀)
    (hrep : ∀ m, ∀ x ∈ strip, x.2 ∉ I → CR.rep (v m) x = 0)
    (hv : ∀ m, ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)).restrict strip, x.2 ∉ I → CR.jet (v m) x = 0)
    (hz : z₀ + ((0 : Q), extend ch _ v) ∈ gluedDomain r U ρ)
    {M : ι → ι → Transfer d} (hM : IsIsolatedCharts M ch I) :
    Strips.gluedMap r G a b (z₀ + ((0 : Q), extend ch _ v)) = Strips.gluedMap r G a b z₀ +
      combineValue M p (extend ch _ (neckEquation a₀ b₀ ((fun m => z₀.2 (ch m)) + v) -
        neckEquation a₀ b₀ (fun m => z₀.2 (ch m)))) := by
  have hread : ∀ m, (z₀.1, combine r p z₀.2 (ch m) + v m) ∈ TR.stripDomain U (ρ (ch m)) :=
    fun m => by
      have h' := hz.2 (ch m)
      rwa [readAt_add_extend hp2 hp hr z₀ hrep, extend_apply] at h'
  have hjet := fun m => ae_stripMap_sub_end hp2 hp hI hI' hr.1 h h₀ hend hz₀ hc₀ hD m (hread m)
    (hv m)
  obtain ⟨y, hy, hy'⟩ : ∃ y, neckEquation a₀ b₀ ((fun m => z₀.2 (ch m)) + v) -
      neckEquation a₀ b₀ (fun m => z₀.2 (ch m)) = y ∧
      ∀ m, neckEquation a₀ b₀ ((fun m => z₀.2 (ch m)) + v) m -
        neckEquation a₀ b₀ (fun m => z₀.2 (ch m)) m = y m := ⟨_, rfl, fun _ => rfl⟩
  simp only [hy'] at hjet
  rw [hy, combineValue_extend hp hM fun m => (hjet m).2]
  exact gluedMap_add_extend hp2 hp hr hG z₀ hrep (fun m => (hjet m).1) fun m => (hjet m).2

/-- **Insertions at an end** change the glued equation by the change of the equation of the
neck. -/
theorem isEndInsertion_gluedMap (hp2 : 2 < p) (hp : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip K) (hI : IsClosed I)
    (hI' : volume (frontier I) = 0)
    (hS : IsIsolatedCharts S.glue ch I) (hS' : IsIsolatedCharts S'.glue ch I)
    (hr : IsIsolatedCharts r ch I) (hG : IsIsolatedCharts G ch I)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h₀ : ∀ m, TR.IsSmoothStripCoeff U₀ (ρ₀ m) (R₀ m) (a₀ m) (b₀ m))
    (hend : ∀ m, ∀ x ∈ strip, x.2 ∈ I → ∀ q ∈ U, ∀ v ∈ ball (0 : Fin d → ℂ) (ρ₀ m),
      a (ch m) x (q, v) = a₀ m x (0, v) ∧ b (ch m) x (q, v) = b₀ m x (0, v))
    {z₀ : Q × (ι → TR.StripSections d p)} (hz₀ : z₀ ∈ gluedDomain r U ρ)
    (hc₀ : (fun m => z₀.2 (ch m)) ∈ neckDomain U₀ ρ₀) {N : Q × S.sections p → S'.values p}
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z₀ + (x.1, (x.2 : ι → TR.StripSections d p)))) :
    IsEndInsertion (W := γ → TR.StripSections d p)
      (V := γ → Lp (Fin d → ℂ) p (volume.restrict strip))
      ((sectionEnd hp hp2 hW hS.1).withParam Q) (valueEnd hp hS'.1) (neckEquation a₀ b₀)
      (neckDomain U₀ ρ₀)
      {x | z₀ + (x.1, (x.2 : ι → TR.StripSections d p)) ∈ gluedDomain r U ρ} N
      fun m => z₀.2 (ch m) := by
  intro f hf w hD hO
  have hrep : ∀ m, ∀ x ∈ strip, x.2 ∉ I → CR.rep (neckMul γ hW f w m) x = 0 :=
    fun m x hx hxI => rep_neckMul_eq_zero hW hf w m hx hxI
  have hinn : (((sectionEnd hp hp2 hW hS.1).withParam Q).inn (neckMul γ hW f w)).2.1 =
      extend ch _ (neckMul γ hW f w) :=
    combine_extend hp2 hp hS hrep
  have hO' : z₀ + ((0 : Q), extend ch _ (neckMul γ hW f w)) ∈ gluedDomain r U ρ :=
    (congrArg (fun η => z₀ + ((0 : Q), η)) hinn).symm ▸ hO
  refine Subtype.ext ((hN _).trans ?_)
  refine ((congrArg (fun η => Strips.gluedMap r G a b (z₀ + ((0 : Q), η))) hinn).trans
    (gluedMap_add_end hp2 hp hI hI' hr hG h h₀ hend hz₀ hc₀ hD hrep
      (fun m => ae_jet_neckMul_eq_zero hW hI hf w m) hO' hS')).trans ?_
  exact congrArg₂ (· + ·) ((hN 0).trans (congrArg _ (add_zero z₀))).symm rfl

end BorderedFloer.Strips.Gluing
