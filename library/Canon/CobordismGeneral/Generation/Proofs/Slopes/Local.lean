import Canon.CobordismGeneral.Generation.Proofs.Classes.Lifting
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Window
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Widen
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Local
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.PartitionOfUnity

/-!
# A convex condition on the lower slopes costs nothing

At the finitely many critical points of a member the differential of the lower times may be
prescribed by shearing with one function of small values.  A partition of unity in the parameters
combines such shears, and the differential at each critical point of a member moved so is a convex
combination of the prescribed ones.  Hence a convex, open, non-empty condition on the differential
of the lower times costs nothing: the class of critical data with it includes by a weak equivalence
at each index in the class without.

## Main results

* `CobordismGeneral.Generation.exists_slopeMove`: shears into a convex condition.
* `CobordismGeneral.Generation.isWeakEquivalence_criticalSub_slope`: such a condition costs
  nothing at any index.
* `CobordismGeneral.Generation.isWeakEquivalence_criticalSub_and`: asking it in a class which
  reads no slope.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.DimensionOne (pullField pullField_map)
open CobordismLow.Generic (IsChartBound Move)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (isAlikeAt_of_isPiece)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CobordismGeneral.Shear (Slot lowerTimes slot slotSlope slotFrame IsWindow)

variable {n : ℕ} {Q R : CriticalData (n + 1) → Prop} {m : ℕ} {k : Fin (n + 1) → ℕ}
  {b : SimplexCategory} {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- A convex condition holds after a convex combination of shifts after which it holds, and
after a part of the combination when it also holds before. -/
theorem shiftSlope_smul_sum {P : CriticalData (n + 1) → Prop} {ι : Type} [Fintype ι]
    {J : CriticalData (n + 1)} (hconv : Convex ℝ {δ | shiftSlope P δ J})
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, r i = 1)
    {δ : ι → Coord (n + 1) →L[ℝ] Fin n → ℝ} (hδ : ∀ i, r i ≠ 0 → shiftSlope P (δ i) J)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (h₀ : θ = 1 ∨ P J) :
    shiftSlope P (θ • ∑ i, r i • δ i) J := by
  have hD : ∑ i, r i • δ i ∈ {δ | shiftSlope P δ J} := by
    rw [← finsum_eq_sum_of_fintype]
    exact hconv.finsum_mem hr (by rwa [finsum_eq_sum_of_fintype]) hδ
  rcases h₀ with rfl | h₀
  · rwa [one_smul]
  · refine hconv.smul_mem_of_zero_mem ?_ hD hθ
    change shiftSlope P 0 J
    rwa [shiftSlope_zero]

/-- Weights of shears subordinate to a finite open cover, over an interval of times: the scale is
reached at half time, before the shears start, and at time one their weights add up to one. -/
theorem exists_shearWeights {X : Type} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    {ι : Type} [Fintype ι]
    (O : ι → Set X) (hO : ∀ i, IsOpen (O i)) (hcov : univ ⊆ ⋃ i, O i) :
    ∃ (a : C(unitInterval × X, ℝ)) (θ : C(unitInterval × X, ℝ)) (ρ : ι → C(X, ℝ)),
      (∀ p, |a p| ≤ 1) ∧ (∀ p, θ p ∈ Icc (0 : ℝ) 1) ∧ (∀ i x, ρ i x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, ∑ i, ρ i x = 1) ∧ (∀ i x, ρ i x ≠ 0 → x ∈ O i) ∧
      (∀ p, θ p ≠ 0 → a p = 1) ∧ (∀ x, a (0, x) = 0 ∧ θ (0, x) = 0) ∧
      ∀ p : unitInterval × X, p.1 = 1 → θ p = 1 := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := ι) isClosed_univ O hO hcov
  refine ⟨⟨fun p ↦ min 1 (2 * p.1), by fun_prop⟩, ⟨fun p ↦ max 0 (2 * p.1 - 1), by fun_prop⟩, ρ,
    fun p ↦ abs_le.2 ⟨le_min (by norm_num) (by linarith [p.1.2.1]), min_le_left _ _⟩,
    fun p ↦ ⟨le_max_left _ _, max_le zero_le_one (by linarith [p.1.2.2])⟩,
    fun i x ↦ ⟨ρ.nonneg i x, ρ.le_one i x⟩,
    fun x ↦ by rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x),
    fun i x hi ↦ hρ i (subset_tsupport _ hi), fun p hp ↦ min_eq_left ?_,
    fun x ↦ by simp, fun p hp ↦ by norm_num [hp]⟩
  by_contra h
  exact hp (max_eq_left (by linarith))

/-- Weights scaled by one factor give the scaled combination of the differentials of shears. -/
theorem sum_mul_smul_slotSlope {ι : Type} [Fintype ι] {N : ℕ} (h : ι → Slot n N → Fin n → ℝ)
    (q : σ.family.total) (c : ℝ) (r : ι → ℝ) :
    ∑ i, (c * r i) • (fderiv ℝ (h i) (slot 1 (projLinear (n + 1) (N + n) q.1.1))).comp
        (slotFrame N q.1.1 (value σ q).1) =
      c • ∑ i, r i • slotSlope (h i) σ q := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _

/-- **Shears into a convex condition.** A family deforms by shears so that at every parameter and
time a convex condition implied by the condition on the slope holds at all critical points where
it holds in the family or the time is one. -/
theorem exists_slopeMove {l : ℕ} (hQ : ∀ J, Q J → J.IsAllowed l) (hR : IsOpenCondition R)
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) → ∃ δ, shiftSlope R δ (ofJet z.1))
    (hσ : HasCriticalPointsIn Q σ) :
    ∃ fam : ∀ a : SimplexCategory,
        C(TopologicalSimplex a.len, unitInterval × TopologicalSimplex b.len) →
        StructuredFamily (fieldStructure (labelType (n + 1))) m k a,
      (∀ {a e : SimplexCategory}
        (w : C(TopologicalSimplex a.len, unitInterval × TopologicalSimplex b.len))
        (v : C(TopologicalSimplex e.len, TopologicalSimplex a.len)),
          pullField v (fam a w) = fam e (w.comp v)) ∧
      (∀ {a : SimplexCategory} (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)),
        fam a ((ContinuousMap.const _ (0 : unitInterval)).prodMk u) = pullField u σ) ∧
      ∀ {P : CriticalData (n + 1) → Prop}, (∀ J, R J → P J) →
        (∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
          Convex ℝ {δ | shiftSlope P δ (ofJet z.1)}) →
        ∀ {a : SimplexCategory}
          (w : C(TopologicalSimplex a.len, unitInterval × TopologicalSimplex b.len)),
          (∀ t, (w t).1 = 1 ∨
            ∀ p : σ.family.total, p.1.2 = (w t).2 → IsCriticalIn P σ p) →
          HasCriticalPointsIn P (fam a w) := by
  classical
  obtain ⟨N, hN⟩ := Generic.exists_isChartBound σ.family
  choose h K O hh hK hO hsO hwin hgood using exists_slopeWindow hQ hR hne hσ hN
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun s _ ↦ mem_iUnion.2 ⟨s, hsO s⟩
  obtain ⟨a₀, lam, ρ, ha, hlam, hρ, hρ₁, hρO, hlama, hzero, hone⟩ :=
    exists_shearWeights (fun i : t ↦ O i) (fun i ↦ hO i) fun s hs ↦ by
      obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (ht hs)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hsi⟩
  let w₀ : C(unitInterval × TopologicalSimplex b.len, t → ℝ) :=
    ⟨fun p i ↦ lam p * ρ i p.2, continuous_pi fun i ↦
      lam.continuous.mul ((ρ i).continuous.comp continuous_snd)⟩
  have hw₀ : ∀ p i, 0 ≤ w₀ p i := fun p i ↦ mul_nonneg (hlam p).1 (hρ i p.2).1
  have hw : ∀ p i, |w₀ p i| ≤ 1 := fun p i ↦ by
    rw [abs_of_nonneg (hw₀ p i)]
    exact mul_le_one₀ (hlam p).2 (hρ i p.2).1 (hρ i p.2).2
  have hsupp : ∀ p i, w₀ p i ≠ 0 → a₀ p = 1 ∧ p.2 ∈ O i := fun p i hi ↦
    ⟨hlama p (left_ne_zero_of_mul hi), hρO i p.2 (right_ne_zero_of_mul hi)⟩
  let F : Move (n + 1) (N + n) (unitInterval × TopologicalSimplex b.len) :=
    Shear.move (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2) a₀ ha w₀ hw
  have hfit : ∀ (a : SimplexCategory) (w : C(TopologicalSimplex a.len,
      unitInterval × TopologicalSimplex b.len)),
      (F.pull w).Fits (DimensionOne.pullFamily (ContinuousMap.snd.comp w) σ.family) := fun a w ↦
    Shear.fits (K := fun r ↦ ⋃ i : t, K i r) (O := fun i : t ↦ O i)
      (hN.mono (Nat.le_add_right N n))
      (fun r ↦ isCompact_iUnion fun i ↦ (hK i r).1)
      (fun r z hz ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact ((hK i r).2 z hi).1)
      (fun r z hz ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact ((hK i r).2 z hi).2)
      (fun i ↦ (hh i).1) (fun i ↦ (hh i).2)
      (fun i q hq hqO hqh r θ hθ ↦ mem_iUnion.2 ⟨i, hwin i q hq hqO hqh r θ hθ⟩)
      (ContinuousMap.snd.comp w) (a₀.comp w) (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _)
      (fun s ↦ hw₀ _) (fun s ↦ by
        change ∑ i, lam (w s) * ρ i (w s).2 ≤ 1
        rw [← Finset.mul_sum, hρ₁, mul_one]
        exact (hlam _).2) fun s i hi ↦ hsupp _ i hi
  refine ⟨fun a w ↦ Move.moveField (pullField (ContinuousMap.snd.comp w) σ) (hfit a w),
    fun w v ↦ Generic.pullField_moveField _ (hfit _ w) v, fun {a} u ↦ ?_, ?_⟩
  · refine Generic.moveField_eq_self _ _ fun q ↦ ?_
    simp [F, Move.pull, Shear.move, Shear.change, w₀, (hzero _).1, (hzero _).2]
  · intro P hRP hconv a w hw' p c hc hcrit
    obtain ⟨q, d, -, hd, hdc, he⟩ := Shear.exists_isFrameChart_of_moveField (fun i : t ↦ (hh i).1)
      (fun i ↦ (hh i).2) (a₀.comp w) (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _)
      (pullField (ContinuousMap.snd.comp w) σ) (hfit a w) p hc hcrit
    refine (congrArg P he).mpr ?_
    have hτ := Stage.isPiece_pullField 0 σ (ContinuousMap.snd.comp w)
    let q' : σ.family.total := ⟨(q.1.1, (w q.1.2).2), hτ.mem_total q.1 q.2⟩
    rw [show value (pullField (ContinuousMap.snd.comp w) σ) q = value σ q' from
      hτ.value_eq q.1 q.2] at hd ⊢
    have hd' : IsFrameChart (fibre σ.family.total q'.1.2) q'.1.1 (value σ q').1 d :=
      { hd with eventually_mem := hd.eventually_mem.mono fun _ hξ ↦ hτ.mem_total _ hξ }
    simp only [ContinuousMap.comp_apply]
    rw [Shear.slopeShift_eq _ (fun i hi ↦ (hsupp (w q.1.2) i hi).1)]
    change shiftSlope P (∑ i : t, _) (criticalData d (value σ q').2)
    rw [criticalData_eq_ofJet hd'.contDiffAt_snd]
    have hsum := sum_mul_smul_slotSlope (σ := σ) (fun i : t ↦ h i) q' (lam (w q.1.2))
      fun i ↦ ρ i q'.1.2
    change shiftSlope P (∑ i : t, (lam (w q.1.2) * ρ i q'.1.2) •
      (fderiv ℝ (h i) (slot 1 (projLinear (n + 1) (N + n) q'.1.1))).comp
        (slotFrame N q'.1.1 (value σ q').1)) _
    rw [hsum]
    have hQz : Q (ofJet (chartJet d (value σ q').2)) := by
      rw [← criticalData_eq_ofJet hd'.contDiffAt_snd]
      exact hσ q' d hd' hdc
    refine shiftSlope_smul_sum (hconv ⟨_, chartJet_symm hd'.contDiffAt_snd _⟩ hQz)
      (fun i ↦ (hρ i _).1) (hρ₁ _) (fun i hi ↦ ?_) (hlam _) ?_
    · have := hgood i q' (hρO i _ hi) d hd' hdc
      rw [criticalData_eq_ofJet hd'.contDiffAt_snd] at this
      exact hRP _ this
    · refine (hw' q.1.2).imp (hone _) fun h₀ ↦ ?_
      rw [← criticalData_eq_ofJet hd'.contDiffAt_snd]
      exact h₀ q' rfl d hd' hdc

/-- **A condition on the slope costs nothing.** For an open condition inside one on allowed data,
both convex in the differential of the lower times, whose values can be met wherever the larger
one holds, the classes of critical data include by weak equivalences at all levels. -/
theorem isWeakEquivalence_criticalSub_slope {l : ℕ} (hRQ : ∀ J, R J → Q J)
    (hQ : ∀ J, Q J → J.IsAllowed l) (hR : IsOpenCondition R)
    (hconvQ : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
      Convex ℝ {δ | shiftSlope Q δ (ofJet z.1)})
    (hconvR : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
      Convex ℝ {δ | shiftSlope R δ (ofJet z.1)})
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) → ∃ δ, shiftSlope R δ (ofJet z.1))
    (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (criticalSub_mono hRQ)).app d) := by
  have := kanComplex_criticalSub R d
  have := kanComplex_criticalSub Q d
  refine (Stage.fieldPullbacks (labelType (n + 1))).isWeakEquivalence_homOfLE_of_deformations
    (criticalSub_mono hRQ)
    (fun {_ _ _} u {_} h ↦ HasCriticalPointsIn.piece h (Stage.isPiece_pullField 0 _ u))
    fun {a} x hx hbd ↦ ?_
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ ⦋a⦌ := x
  obtain ⟨fam, hnat, hzero, hmem⟩ := exists_slopeMove hQ hR hne (σ := σ) hx
  have hbdry : ∀ s : TopologicalSimplex a, (∃ j, s j = 0) →
      ∀ p : σ.family.total, p.1.2 = s → IsCriticalIn R σ p := by
    rintro s ⟨i, hi⟩ p rfl
    cases a with
    | zero =>
      have h₁ := p.1.2.2.2
      rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
      exact absurd (hi.symm.trans h₁) zero_ne_one
    | succ a =>
      obtain ⟨s', hs'⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i p.1.2 hi
      have h₂ := hbd (SimplexCategory.δ i) fun hs ↦ by
        obtain ⟨j, hj⟩ := hs i
        exact Fin.succAbove_ne i j hj
      rw [← (Stage.fieldPullbacks (labelType (n + 1))).pull_map (a := a) (b := a + 1)
        (SimplexCategory.δ i) x] at h₂
      let u : C(TopologicalSimplex a, TopologicalSimplex (a + 1)) :=
        TopologicalSimplex.map (SimplexCategory.δ i)
      have hp : ((p.1.1, s') : Point (n + 1) a) ∈ (pullField (a := ⦋a⦌) u σ).family.total := by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        exact mem_iUnion.2 ⟨β, show (p.1.1, u s') ∈ _ by rwa [show u s' = p.1.2 from hs']⟩
      have h₃ := ((isPointProperty_isCriticalIn hR).congr
        (isAlikeAt_of_isPiece (Stage.isPiece_pullField 0 σ u) ⟨_, hp⟩)).1 (h₂ ⟨_, hp⟩)
      rwa [show (⟨(p.1.1, u s'), _⟩ : σ.family.total) = p from
        Subtype.ext (Prod.ext rfl hs')] at h₃
  refine ⟨fun {a'} w ↦ fam ⦋a'⦌ w, fun {a' a''} α w ↦
    (pullField_map α _).symm.trans (hnat (a := ⦋a''⦌) (e := ⦋a'⦌) w (TopologicalSimplex.map α)),
    fun u ↦ hzero u, fun w ↦ hmem hRQ hconvQ w fun t ↦ Or.inr fun p _ ↦ hx p, fun w hw ↦ ?_⟩
  exact hmem (fun _ h ↦ h) hconvR w fun t ↦ (hw t).imp id (hbdry _)

/-- A convex condition on the differential of the lower times, open and possible at all data of a
class of allowed data which reads no slope, asked as well gives weak equivalences at all levels. -/
theorem isWeakEquivalence_criticalSub_and {l : ℕ} (hQ : ∀ J, Q J → J.IsAllowed l)
    (hopen : IsOpenCondition fun J ↦ Q J ∧ R J)
    (hfree : ∀ (J : CriticalData (n + 1)) s, Q { J with slope := s } ↔ Q J)
    (hrows : ∀ (J : CriticalData (n + 1)) (s s' : Coord (n + 1) → Coord (n + 1)),
      (∀ v (j : Fin n), s v j.castSucc = s' v j.castSucc) →
        R { J with slope := s } → R { J with slope := s' })
    (hconv : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
      Convex ℝ ({T | R { ofJet z.1 with slope := ⇑T }} :
        Set (Coord (n + 1) →L[ℝ] Coord (n + 1))))
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
      ∃ T : Coord (n + 1) →L[ℝ] Coord (n + 1), R { ofJet z.1 with slope := T })
    (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence
      ((Local.Sub.homOfLE (criticalSub_mono fun J (h : Q J ∧ R J) ↦ h.1)).app d) := by
  refine isWeakEquivalence_criticalSub_slope (fun _ h ↦ h.1) hQ hopen
    (fun z hz δ hδ ε hε a c _ _ _ ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) d
  · exact (hfree _ _).2 hz
  · have h : Convex ℝ ({δ | R { ofJet z.1 with slope := ⇑(z.1.2.2.1 + lowerTimes.comp δ) }} :
        Set (Coord (n + 1) →L[ℝ] Fin n → ℝ)) :=
      ((hconv z hz).translate_preimage_right z.1.2.2.1).linear_preimage
        (ContinuousLinearMap.compL ℝ (Coord (n + 1)) (Fin n → ℝ) (Coord (n + 1))
          (lowerTimes (n := n))).toLinearMap
    intro δ hδ ε hε a c ha hc hac
    exact ⟨(hfree _ _).2 hz, h hδ.2 hε.2 ha hc hac⟩
  · obtain ⟨T, hT⟩ := hne z hz
    refine ⟨(ContinuousLinearMap.pi fun j : Fin n ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j.castSucc).comp
        (T - z.1.2.2.1), (hfree _ _).2 hz, hrows _ _ _ (fun v j ↦ ?_) hT⟩
    simp [ofJet]

end CobordismGeneral.Generation
