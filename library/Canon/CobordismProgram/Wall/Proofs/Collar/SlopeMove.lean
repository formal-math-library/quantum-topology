import Canon.CobordismGeneral.Generation.Proofs.Slopes.Local
import Canon.CobordismProgram.Wall.Proofs.Collar.Filler
import Canon.CobordismProgram.Wall.Proofs.Collar.Hessian
import Canon.CobordismProgram.Wall.Proofs.Collar.ShearMove
import Canon.CobordismProgram.Wall.Proofs.Collar.SlopeWindow
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseStep

/-!
# A convex condition on the slopes along a collar costs nothing

At the centres on the wall of collared bordisms the differential of the lower times may be shifted
into any open convex condition which some shift vanishing along the collar meets, by shears which
keep the collar.  So at each index such a condition on the data on the wall, asked among collared
bordisms, includes by a weak equivalence in the class without it.

## Main results

* `CobordismProgram.Collar.exists_wallSlopeMove`: shears into a convex condition.
* `CobordismProgram.Collar.isWeakEquivalence_wallSlope`: such a condition costs nothing.
* `CobordismProgram.Collar.isLocal_wallSlope_and`: asking it in a class which reads no slope.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionOne (pullField pullField_map)
open CobordismLow.Generic (Move)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Tower (isAlikeAt_of_isPiece)
open CobordismGeneral (CriticalData SymmetricJet labelType IsOpenCondition IsCriticalIn ofJet)
open CobordismGeneral.Generation (Coord shiftSlope shiftSlope_smul_sum exists_shearWeights
  sum_mul_smul_slotSlope)
open CobordismGeneral.Shear (Slot slot slotFrame lowerTimes)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

open CobordismLow

variable {n : ℕ} {Q R : CriticalData (n + 1) → Prop} {m : ℕ} {k : Fin (n + 1) → ℕ}
  {b : SimplexCategory} {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- **Shears along a collar into a convex condition.** A collared family deforms through collared
ones by shears so that at every parameter and time a convex condition implied by the condition on
the slope holds at all centres on the wall where it holds in the family or the time is one. -/
theorem exists_wallSlopeMove {l : ℕ} (hQ : ∀ J, Q J → J.IsAllowed l) (hR : IsOpenCondition R)
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) → Relative.IsWallSplit (ofJet z.1) →
      ∃ δ, δ (Pi.single (Fin.last n) 1) = 0 ∧ shiftSlope R δ (ofJet z.1))
    (hcol : HasCollar σ) (hσ : ∀ q, Relative.atWall (IsCriticalIn Q) σ q)
    (hsplit : ∀ q, Relative.atWall (IsCriticalIn Relative.IsWallSplit) σ q) :
    ∃ fam : ∀ a : SimplexCategory,
        C(Canon.TopologicalSimplex a.len, unitInterval × Canon.TopologicalSimplex b.len) →
        StructuredFamily (fieldStructure (labelType (n + 1))) m k a,
      (∀ {a e : SimplexCategory}
        (w : C(Canon.TopologicalSimplex a.len, unitInterval × Canon.TopologicalSimplex b.len))
        (v : C(Canon.TopologicalSimplex e.len, Canon.TopologicalSimplex a.len)),
          pullField v (fam a w) = fam e (w.comp v)) ∧
      (∀ {a : SimplexCategory}
        (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len)),
        fam a ((ContinuousMap.const _ (0 : unitInterval)).prodMk u) = pullField u σ) ∧
      (∀ {a : SimplexCategory}
        (w : C(Canon.TopologicalSimplex a.len, unitInterval × Canon.TopologicalSimplex b.len)),
        HasCollar (fam a w)) ∧
      ∀ {P : CriticalData (n + 1) → Prop}, (∀ J, R J → P J) →
        (∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
          Convex ℝ {δ | shiftSlope P δ (ofJet z.1)}) →
        ∀ {a : SimplexCategory}
          (w : C(Canon.TopologicalSimplex a.len, unitInterval × Canon.TopologicalSimplex b.len)),
          (∀ t, (w t).1 = 1 ∨
            ∀ p : σ.family.total, p.1.2 = (w t).2 → Relative.atWall (IsCriticalIn P) σ p) →
          ∀ q, Relative.atWall (IsCriticalIn P) (fam a w) q := by
  classical
  obtain ⟨N, hN₀⟩ := Generic.exists_isChartBound σ.family
  have hN : Generic.IsChartBound σ.family (N + 1) := hN₀.mono N.le_succ
  choose h K O hh hinv hK hO hsO hwin hgood using
    exists_wallSlopeWindow hQ hR hne hcol hσ hsplit hN
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO fun s _ ↦ mem_iUnion.2 ⟨s, hsO s⟩
  obtain ⟨a₀, lam, ρ, ha, hlam, hρ, hρ₁, hρO, hlama, hzero, hone⟩ :=
    exists_shearWeights (fun i : t ↦ O i) (fun i ↦ hO i) fun s hs ↦ by
      obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 (ht hs)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hsi⟩
  let w₀ : C(unitInterval × Canon.TopologicalSimplex b.len, t → ℝ) :=
    ⟨fun p i ↦ lam p * ρ i p.2, continuous_pi fun i ↦
      lam.continuous.mul ((ρ i).continuous.comp continuous_snd)⟩
  have hw₀ : ∀ p i, 0 ≤ w₀ p i := fun p i ↦ mul_nonneg (hlam p).1 (hρ i p.2).1
  have hw : ∀ p i, |w₀ p i| ≤ 1 := fun p i ↦ by
    rw [abs_of_nonneg (hw₀ p i)]
    exact mul_le_one₀ (hlam p).2 (hρ i p.2).1 (hρ i p.2).2
  have hsupp : ∀ p i, w₀ p i ≠ 0 → a₀ p = 1 ∧ p.2 ∈ O i := fun p i hi ↦
    ⟨hlama p (left_ne_zero_of_mul hi), hρO i p.2 (right_ne_zero_of_mul hi)⟩
  let F : Move (n + 1) (N + 1 + n) (unitInterval × Canon.TopologicalSimplex b.len) :=
    CobordismGeneral.Shear.move (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2) a₀ ha w₀ hw
  have hfit : ∀ (a : SimplexCategory) (w : C(Canon.TopologicalSimplex a.len,
      unitInterval × Canon.TopologicalSimplex b.len)),
      (F.pull w).Fits (DimensionOne.pullFamily (ContinuousMap.snd.comp w) σ.family) := fun a w ↦
    CobordismGeneral.Shear.fits (K := fun r ↦ ⋃ i : t, K i r) (O := fun i : t ↦ O i)
      (hN.mono (Nat.le_add_right (N + 1) n))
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
    fun w v ↦ Generic.pullField_moveField _ (hfit _ w) v, fun {a} u ↦ ?_, fun {a} w ↦ ?_, ?_⟩
  · refine Generic.moveField_eq_self _ _ fun q ↦ ?_
    simp [F, Move.pull, CobordismGeneral.Shear.move, CobordismGeneral.Shear.change, w₀,
      (hzero _).1, (hzero _).2]
  · exact HasCollar.moveField (x := pullField (ContinuousMap.snd.comp w) σ)
      (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2) (a₀.comp w)
      (fun s ↦ ha _) (w₀.comp w) (fun s ↦ hw _) (hfit a w)
      (hcol.piece (Stage.isPiece_pullField 0 σ (ContinuousMap.snd.comp w))) fun i ↦ hinv i
  intro P hRP hconv a w hw' p hp₀ c hc hcrit
  obtain ⟨q, d, hq0, hd, hdc, he⟩ := exists_frameChart_oldPoint
    (x := pullField (ContinuousMap.snd.comp w) σ)
    (fun i : t ↦ (hh i).1) (fun i ↦ (hh i).2) (a₀.comp w) (fun s ↦ ha _) (w₀.comp w)
    (fun s ↦ hw _) (hfit a w) p hc hcrit
  replace hq0 : q.1.1.1 0 = 0 := hq0.trans hp₀
  refine (congrArg P he).mpr ?_
  have hτ := Stage.isPiece_pullField 0 σ (ContinuousMap.snd.comp w)
  let q' : σ.family.total := ⟨(q.1.1, (w q.1.2).2), hτ.mem_total q.1 q.2⟩
  rw [show Opens.value (pullField (ContinuousMap.snd.comp w) σ) q = Opens.value σ q' from
    hτ.value_eq q.1 q.2] at hd ⊢
  have hd' : CobordismGeneral.IsFrameChart (fibre σ.family.total q'.1.2) q'.1.1
      (Opens.value σ q').1 d :=
    { hd with eventually_mem := hd.eventually_mem.mono fun _ hξ ↦ hτ.mem_total _ hξ }
  simp only [ContinuousMap.comp_apply]
  rw [CobordismGeneral.Shear.slopeShift_eq _ (fun i hi ↦ (hsupp (w q.1.2) i hi).1)]
  change shiftSlope P (∑ i : t, _) (CobordismGeneral.criticalData d (Opens.value σ q').2)
  rw [CobordismGeneral.criticalData_eq_ofJet hd'.contDiffAt_snd]
  have hsum := sum_mul_smul_slotSlope (σ := σ) (fun i : t ↦ h i) q' (lam (w q.1.2))
    fun i ↦ ρ i q'.1.2
  change shiftSlope P (∑ i : t, (lam (w q.1.2) * ρ i q'.1.2) •
    (fderiv ℝ (h i) (slot 1 (projLinear (n + 1) (N + 1 + n) q'.1.1))).comp
      (slotFrame (N + 1) q'.1.1 (Opens.value σ q').1)) _
  rw [hsum]
  have hQz : Q (ofJet (CobordismGeneral.chartJet d (Opens.value σ q').2)) := by
    rw [← CobordismGeneral.criticalData_eq_ofJet hd'.contDiffAt_snd]
    exact hσ q' hq0 d hd' hdc
  refine shiftSlope_smul_sum
    (hconv ⟨_, CobordismGeneral.chartJet_symm hd'.contDiffAt_snd _⟩ hQz)
    (fun i ↦ (hρ i _).1) (hρ₁ _) (fun i hi ↦ ?_) (hlam _) ?_
  · have := hgood i q' (hρO i _ hi) hq0 d hd' hdc
    rw [CobordismGeneral.criticalData_eq_ofJet hd'.contDiffAt_snd] at this
    exact hRP _ this
  · refine (hw' q.1.2).imp (hone _) fun h₀ ↦ ?_
    rw [← CobordismGeneral.criticalData_eq_ofJet hd'.contDiffAt_snd]
    exact h₀ q' rfl hq0 d hd' hdc

/-- **A condition on the slope costs nothing along a collar.** For an open condition inside one on
allowed data, both convex in the differential of the lower times, met after some shift vanishing
along the collar wherever the larger one holds at split data, the collared bordisms with the data
on the wall in it include at each index by a weak equivalence in those with data in the larger. -/
theorem isWeakEquivalence_wallSlope {l : ℕ} (hRQ : ∀ J, R J → Q J)
    (hQ : ∀ J, Q J → J.IsAllowed l) (hQo : IsOpenCondition Q) (hR : IsOpenCondition R)
    (hconvQ : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
      Convex ℝ {δ | shiftSlope Q δ (ofJet z.1)})
    (hconvR : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) →
      Convex ℝ {δ | shiftSlope R δ (ofJet z.1)})
    (hne : ∀ z : SymmetricJet (n + 1), Q (ofJet z.1) → Relative.IsWallSplit (ofJet z.1) →
      ∃ δ, δ (Pi.single (Fin.last n) 1) = 0 ∧ shiftSlope R δ (ofJet z.1))
    (hle : Local.Sub.inter (Relative.wallCriticalSub hR) (collarSub n) ≤
      Local.Sub.inter (Relative.wallCriticalSub hQo) (collarSub n))
    (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hle).app d) := by
  have hdecided : ∀ {Q₀ : CriticalData (n + 1) → Prop} (hQ₀ : IsOpenCondition Q₀) {a : ℕ}
      (x : ((fieldBord (labelType (n + 1))).obj d) _⦋a⦌),
      (Relative.wallCriticalSub hQ₀).Mem x ↔ ∀ s : Canon.TopologicalSimplex a,
        (Relative.wallCriticalSub hQ₀).Mem ((Stage.fieldPullbacks (labelType (n + 1))).pull
          (ContinuousMap.const (Canon.TopologicalSimplex 0) s) x) := by
    intro Q₀ hQ₀ a x
    have hpt := Relative.isPointProperty_atWall
      (CobordismGeneral.isPointProperty_isCriticalIn hQ₀)
    let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ ⦋a⦌ := x
    refine ⟨fun h s ↦ Tower.isHereditary_pointSub hpt 0 σ _ _ (Stage.isPiece_pullField 0 σ _) h,
      fun h p ↦ ?_⟩
    let u : C(Canon.TopologicalSimplex 0, Canon.TopologicalSimplex a) :=
      ContinuousMap.const _ p.1.2
    have hp : ((p.1.1, stdSimplex.vertex 0) : Point (n + 1) 0) ∈
        (pullField (a := ⦋0⦌) u σ).family.total := by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
      exact mem_iUnion.2 ⟨β, hβ⟩
    exact (hpt.congr (isAlikeAt_of_isPiece (Stage.isPiece_pullField 0 σ u) ⟨_, hp⟩)).1
      (h p.1.2 ⟨_, hp⟩)
  have := kanComplex_inter_collarSub (d := d) (Relative.wallCriticalSub hR) (hdecided hR)
  have := kanComplex_inter_collarSub (d := d) (Relative.wallCriticalSub hQo) (hdecided hQo)
  refine (Stage.fieldPullbacks (labelType (n + 1))).isWeakEquivalence_homOfLE_of_deformations hle
    (fun {_ _ _} u {σ} h ↦ ⟨Tower.isHereditary_pointSub (Relative.isPointProperty_atWall
      (CobordismGeneral.isPointProperty_isCriticalIn hQo)) 0 σ _ u
        (Stage.isPiece_pullField 0 σ u) h.1, mem_pull_collarSub u h.2⟩)
    fun {a} x hx hbd ↦ ?_
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ ⦋a⦌ := x
  obtain ⟨fam, hnat, hzero, hcol, hmem⟩ := exists_wallSlopeMove hQ hR hne (σ := σ) hx.2 hx.1
    (hasWallSplit_collarSub n hx.2)
  have hbdry : ∀ s : Canon.TopologicalSimplex a, (∃ j, s j = 0) →
      ∀ p : σ.family.total, p.1.2 = s → Relative.atWall (IsCriticalIn R) σ p := by
    rintro s ⟨i, hi⟩ p rfl
    cases a with
    | zero =>
      have h₁ := p.1.2.2.2
      rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
      exact absurd (hi.symm.trans h₁) zero_ne_one
    | succ a =>
      obtain ⟨s', hs'⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i p.1.2 hi
      have h₂ := (hbd (SimplexCategory.δ i) fun hs ↦ by
        obtain ⟨j, hj⟩ := hs i
        exact Fin.succAbove_ne i j hj).1
      rw [← (Stage.fieldPullbacks (labelType (n + 1))).pull_map (a := a) (b := a + 1)
        (SimplexCategory.δ i) x] at h₂
      let u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex (a + 1)) :=
        Canon.TopologicalSimplex.map (SimplexCategory.δ i)
      have hp : ((p.1.1, s') : Point (n + 1) a) ∈ (pullField (a := ⦋a⦌) u σ).family.total := by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        exact mem_iUnion.2 ⟨β, show (p.1.1, u s') ∈ _ by rwa [show u s' = p.1.2 from hs']⟩
      have h₃ := ((Relative.isPointProperty_atWall
        (CobordismGeneral.isPointProperty_isCriticalIn hR)).congr
          (isAlikeAt_of_isPiece (Stage.isPiece_pullField 0 σ u) ⟨_, hp⟩)).1 (h₂ ⟨_, hp⟩)
      rwa [show (⟨(p.1.1, u s'), _⟩ : σ.family.total) = p from
        Subtype.ext (Prod.ext rfl hs')] at h₃
  refine ⟨fun {a'} w ↦ fam ⦋a'⦌ w, fun {a' a''} α w ↦
    (pullField_map α _).symm.trans
      (hnat (a := ⦋a''⦌) (e := ⦋a'⦌) w (Canon.TopologicalSimplex.map α)),
    fun u ↦ hzero u, fun w ↦ ⟨hmem hRQ hconvQ w fun t ↦ Or.inr fun p _ ↦ hx.1 p, hcol w⟩,
    fun w hw ↦ ⟨?_, hcol w⟩⟩
  exact hmem (fun _ h ↦ h) hconvR w fun t ↦ (hw t).imp id (hbdry _)

/-- A convex condition on the differential of the lower times, open and met at split data by a
differential vanishing along the collar, asked as well on the wall in a collared class of allowed
data which reads no slope, includes locally in that class. -/
theorem isLocal_wallSlope_and {l : ℕ} (hQ : ∀ J, Q J → J.IsAllowed l) (hQo : IsOpenCondition Q)
    (hopen : IsOpenCondition fun J ↦ Q J ∧ R J)
    (hfree : ∀ (J : CriticalData (n + 1)) s, Q { J with slope := s } ↔ Q J)
    (hrows : ∀ (J : CriticalData (n + 1)) (s s' : Coord (n + 1) → Coord (n + 1)),
      (∀ v (j : Fin n), s v j.castSucc = s' v j.castSucc) →
        R { J with slope := s } → R { J with slope := s' })
    (hconv : ∀ J : CriticalData (n + 1), Convex ℝ ({T | R { J with slope := ⇑T }} :
      Set (Coord (n + 1) →L[ℝ] Coord (n + 1))))
    (hne : ∀ J : CriticalData (n + 1), J.IsRegular → Relative.IsWallSplit J → Q J →
      ∃ T : Coord (n + 1) →L[ℝ] Coord (n + 1),
        T (Pi.single (Fin.last n) 1) = 0 ∧ R { J with slope := T })
    (hle : Local.Sub.inter (Relative.wallCriticalSub hopen) (collarSub n) ≤
      Local.Sub.inter (Relative.wallCriticalSub hQo) (collarSub n)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  refine Local.isLocal_of_levelwise (isWeakEquivalence_wallSlope (fun _ h ↦ h.1) hQ hQo hopen
    (fun z hz δ hδ ε hε a c _ _ _ ↦ (hfree _ _).2 hz) (fun z hz ↦ ?_) (fun z hz hs ↦ ?_) hle)
  · have h : Convex ℝ ({δ | R { ofJet z.1 with slope := ⇑(z.1.2.2.1 + lowerTimes.comp δ) }} :
        Set (Coord (n + 1) →L[ℝ] Fin n → ℝ)) :=
      ((hconv (ofJet z.1)).translate_preimage_right z.1.2.2.1).linear_preimage
        (ContinuousLinearMap.compL ℝ (Coord (n + 1)) (Fin n → ℝ) (Coord (n + 1))
          (lowerTimes (n := n))).toLinearMap
    intro δ hδ ε hε a c ha hc hac
    exact ⟨(hfree _ _).2 hz, h hδ.2 hε.2 ha hc hac⟩
  · obtain ⟨T, hT₀, hT⟩ := hne _ (CobordismGeneral.Generation.isRegular_ofJet z) hs hz
    refine ⟨(ContinuousLinearMap.pi fun j : Fin n ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) j.castSucc).comp
        (T - z.1.2.2.1), funext fun j ↦ ?_, (hfree _ _).2 hz, hrows _ _ _ (fun v j ↦ ?_) hT⟩
    · simp [hT₀, show z.1.2.2.1 (Pi.single (Fin.last n) 1) j.castSucc = 0 from
        congrFun hs.2.2 j.castSucc]
    · simp [ofJet]

end CobordismProgram.Collar
