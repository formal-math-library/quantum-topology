import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Regular
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Levels of bordisms without critical points of the last time

A family of bordisms without critical points of the last time is cut by a level of that time,
chosen continuously in the parameter inside the box, in a family of bordisms with one direction
and one dimension less.  The tangent spaces of the cut are the vectors of the old ones which keep
the level.

## Main definitions

* `CobordismLow.Slices.levelPoint`: a point placed on a level of the last time.
* `CobordismLow.Slices.middle`: the middle of the span of the last intervals.
* `CobordismLow.Slices.sliceFamily`: the cut of a family at the middle level.

## Main results

* `CobordismLow.Slices.verticalTangent_sliceFamily`: the tangent spaces of the cut.
-/

open CategoryTheory Set Canon Canon.Bordism

namespace CobordismLow.Slices

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ}

/-- A point placed on the level `c` of a further, last time. -/
def levelPoint (c : Canon.TopologicalSimplex l → ℝ) (p : Point n l) : Point (n + 1) l :=
  ((p.1.1, Fin.snoc p.1.2 (c p.2)), p.2)

/-- Vectors which keep the levels of the last time. -/
def levelVector : Ambient n →ₗ[ℝ] Ambient (n + 1) where
  toFun e := (e.1, Fin.snoc e.2 0)
  map_add' e e' := Prod.ext rfl (funext fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp)
  map_smul' r e := Prod.ext rfl (funext fun j ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp)

/-- Placing points on a continuously chosen level is continuous. -/
theorem continuous_levelPoint {c : Canon.TopologicalSimplex l → ℝ} (hc : Continuous c) :
    Continuous (levelPoint (n := n) c) := by
  refine ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j ↦ ?_)).prodMk
    continuous_snd
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.snoc_last]
    exact hc.comp continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)

/-- The grid of the directions before the last. -/
def initGrid (I : IntervalGrid k l) : IntervalGrid (fun i : Fin n ↦ k i.castSucc) l :=
  fun i ↦ I i.castSucc

/-- The middle of the span of the last intervals. -/
noncomputable def middle (I : IntervalGrid k l) (s : Canon.TopologicalSimplex l) : ℝ :=
  ((I (Fin.last n)).lo 0 s + (I (Fin.last n)).hi (Fin.last _) s) / 2

/-- The middle of the span depends continuously on the parameter. -/
theorem continuous_middle (I : IntervalGrid k l) : Continuous (middle I) :=
  (((I _).continuous_lo _).add ((I _).continuous_hi _)).div_const 2

/-- A point on the middle level is over the box when it is over the box of the earlier
directions. -/
theorem levelPoint_mem_box_iff (I : IntervalGrid k l) (p : Point n l) :
    timeParam (levelPoint (middle I) p) ∈ I.box ↔ timeParam p ∈ (initGrid I).box := by
  have hlt : (I (Fin.last n)).lo 0 p.2 < (I (Fin.last n)).hi (Fin.last _) p.2 :=
    ((I (Fin.last n)).lo_lt_hi 0 p.2).trans_le
      ((I (Fin.last n)).monotone_hi p.2 (Fin.le_last 0))
  simp only [IntervalGrid.box, timeParam, levelPoint, initGrid]
  refine ⟨fun h i ↦ by simpa using h i.castSucc,
    fun h j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j⟩
  · simp only [Fin.snoc_last, Set.mem_Ioo, middle]
    constructor <;> linarith
  · simpa using h i

variable {I : IntervalGrid k l} {M : Set (Point (n + 1) l)}

/-- The cut at the middle level in finitely many coordinates, with its tangent spaces. -/
theorem exists_chart_level (hM : IsBordismFamily I M)
    (h : ∀ p ∈ M, SurjectsOntoTimesFrom (verticalTangent M p) (Fin.last n)) :
    ∃ N : ℕ, (∀ p ∈ levelPoint (middle I) ⁻¹' M, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      IsFibrewiseSubmanifold n (inclPoint N ⁻¹' (levelPoint (middle I) ⁻¹' M)) ∧
      ∀ p ∈ levelPoint (middle I) ⁻¹' M,
        verticalTangent (levelPoint (middle I) ⁻¹' M) p =
          (verticalTangent M (levelPoint (middle I) p)).comap levelVector := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  have hN' : ∀ p ∈ levelPoint (middle I) ⁻¹' M, ∀ j, N ≤ j → p.1.1 j = 0 := fun p hp ↦
    hN (levelPoint (middle I) p) hp
  let c₀ : Canon.TopologicalSimplex l → Fin (n + 1) → ℝ := fun s ↦
    Pi.single (Fin.last n) (middle I s)
  let L : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun e ↦ (e.1, Fin.snoc e.2 0)
        map_add' := fun e e' ↦ Prod.ext rfl (funext fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp)
        map_smul' := fun r e ↦ Prod.ext rfl (funext fun j ↦ by
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp) }
  let Ψ : ((Fin N → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l →
      (Fin N → ℝ) × (Fin (n + 1) → ℝ) := fun q ↦ L q.1 + (0, c₀ q.2)
  have hpt : ∀ q, levelPoint (middle I) (inclPoint N q) = inclPoint N (Ψ q, q.2) := fun q ↦ by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) rfl
    · by_cases hj : j < N <;> simp [levelPoint, inclPoint, Ψ, L, hj]
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
        simp [levelPoint, inclPoint, Ψ, L, c₀, Fin.castSucc_ne_last]
  have hc₀ : Continuous c₀ := (continuous_single (Fin.last n)).comp (continuous_middle I)
  have hΨ : IsSmoothAlongFibres Ψ univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun x ↦ L x.1 + (0, x.2)) ((L.contDiff.comp contDiff_fst).add
        (contDiff_const.prodMk contDiff_snd)) hc₀ univ
  have hdΨ : ∀ q, fibreDeriv Ψ q = L := fun q ↦
    ((L.hasFDerivAt (x := q.1)).add_const ((0 : Fin N → ℝ), c₀ q.2)).fderiv
  have hd : n + Module.finrank ℝ ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) =
      (n + 1) + Module.finrank ℝ ((Fin N → ℝ) × (Fin n → ℝ)) := by
    simp
    omega
  obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := n) continuous_id isOpen_univ hΨ hd
    fun q _ hqM ↦ by
      refine eq_top_iff.2 fun w _ ↦ ?_
      obtain ⟨a, ha, haw⟩ := h (inclPoint N (Ψ q, q.2)) hqM w.2
      rw [verticalTangent_inclPoint hN] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      refine Submodule.mem_sup.2
        ⟨_, ⟨(w.1 - a'.1, fun i ↦ w.2 i.castSucc - a'.2 i.castSucc), rfl⟩, a', ha', ?_⟩
      rw [ContinuousLinearMap.coe_coe, hdΨ]
      refine Prod.ext (by simp [L]) (funext fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j)
      · simpa [L, inclLinear] using haw (Fin.last n) le_rfl
      · simp [L]
  have hset : inclPoint N ⁻¹' (levelPoint (middle I) ⁻¹' M) =
      univ ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' (inclPoint N ⁻¹' M) := by
    ext q
    simp [hpt]
  refine ⟨N, hN', hset ▸ hsub, fun p hp ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN' p hp)
  have hq : q ∈ univ ∩ (fun q ↦ (Ψ q, id q.2)) ⁻¹' (inclPoint N ⁻¹' M) := hset ▸ hp
  rw [verticalTangent_inclPoint hN', hpt, verticalTangent_inclPoint hN, hset]
  refine (congrArg _ (htan q hq)).trans (Submodule.ext fun e ↦ ⟨?_, fun he ↦ ?_⟩)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨fibreDeriv Ψ q v, hv, ?_⟩
    rw [hdΨ]
    exact Prod.ext (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, levelVector, L, hj])
      (funext fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [inclLinear, levelVector, L])
  · obtain ⟨a', ha', hea⟩ := he
    have ht : a'.2 = Fin.snoc e.2 0 := by
      simpa [inclLinear, levelVector] using congrArg Prod.snd hea
    have hd' : fibreDeriv Ψ q (a'.1, e.2) = a' := by
      rw [hdΨ]
      exact Prod.ext rfl ht.symm
    refine ⟨(a'.1, e.2), show fibreDeriv Ψ q (a'.1, e.2) ∈ _ from hd'.symm ▸ ha', ?_⟩
    exact Prod.ext (Eq.trans (b := ((inclLinear (n + 1) N).toLinearMap a').1)
      (funext fun j ↦ by by_cases hj : j < N <;> simp [inclLinear, hj])
      (congrArg Prod.fst hea :)) rfl

/-- **The cut at the middle level is a family of bordisms.** -/
theorem isBordismFamily_level (hM : IsBordismFamily I M)
    (h : ∀ p ∈ M, SurjectsOntoTimesFrom (verticalTangent M p) (Fin.last n)) :
    IsBordismFamily (initGrid I) (levelPoint (middle I) ⁻¹' M) := by
  obtain ⟨N, hN, hfam, htan⟩ := exists_chart_level hM h
  have hclosed : ∀ p ∈ closure (levelPoint (middle I) ⁻¹' M),
      timeParam p ∈ (initGrid I).box → p ∈ levelPoint (middle I) ⁻¹' M := fun p hp hb ↦
    hM.isClosed _ (map_mem_closure (continuous_levelPoint (continuous_middle I)) hp fun _ hq ↦ hq)
      ((levelPoint_mem_box_iff I p).2 hb)
  have hbdd : Bornology.IsBounded
      ((fun p : Point n l ↦ p.1.1) '' (levelPoint (middle I) ⁻¹' M)) :=
    hM.bounded.subset <| by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  exact
    { mem_box := fun p hp ↦ (levelPoint_mem_box_iff I p).1 (hM.mem_box _ hp)
      exists_chart := ⟨N, hN, hfam⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp i j hij w ↦ by
        obtain ⟨e, he, hew⟩ := hM.submersive _ hp i.castSucc j
          (by simpa [levelPoint, initGrid] using hij) (Fin.snoc w 0)
        refine ⟨(e.1, fun i' ↦ e.2 i'.castSucc), ?_, fun i' hi' ↦ ?_⟩
        · rw [htan p hp, Submodule.mem_comap]
          convert he using 1
          refine Prod.ext rfl (funext fun i' ↦ Fin.lastCases ?_ (fun i'' ↦ ?_) i')
          · simpa [levelVector] using (hew (Fin.last n) (Fin.le_last _)).symm
          · simp [levelVector]
        · simpa using hew i'.castSucc (Fin.castSucc_le_castSucc_iff.2 hi') }

variable {a : SimplexCategory} (σ : BordismFamily (n + 1) m k a.len)

/-- A family without critical points of the last time cut at the middle of the span of the last
intervals. -/
noncomputable def sliceFamily (h : IsRegular σ) :
    BordismFamily n m (fun i : Fin n ↦ k i.castSucc) a.len where
  intervals := initGrid σ.intervals
  part β := levelPoint (middle σ.intervals) ⁻¹' σ.part β
  isBordismFamily β := isBordismFamily_level (σ.isBordismFamily β) fun p hp ↦ by
    rw [σ.verticalTangent_part hp]
    exact h p (σ.mem_total_of_mem_part hp)
  disjoint _ _ hne :=
    Set.disjoint_left.2 fun _ hp hq ↦ Set.disjoint_left.1 (σ.disjoint hne) hp hq

/-- The points of the cut are the points of the family on the middle level. -/
theorem mem_total_sliceFamily {h : IsRegular σ} {p : Point n a.len} :
    p ∈ (sliceFamily σ h).total ↔ levelPoint (middle σ.intervals) p ∈ σ.total := by
  simp [BordismFamily.total, sliceFamily]

/-- The tangent spaces of the cut are the vectors of the old ones which keep the level. -/
theorem verticalTangent_sliceFamily {h : IsRegular σ} {p : Point n a.len}
    (hp : p ∈ (sliceFamily σ h).total) :
    verticalTangent (sliceFamily σ h).total p =
      (verticalTangent σ.total (levelPoint (middle σ.intervals) p)).comap levelVector := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨N, -, -, htan⟩ := exists_chart_level (σ.isBordismFamily β) fun q hq ↦ by
    rw [σ.verticalTangent_part hq]
    exact h q (σ.mem_total_of_mem_part hq)
  rw [← (sliceFamily σ h).verticalTangent_part hβ, ← σ.verticalTangent_part (β := β) hβ]
  exact htan p hβ

end CobordismLow.Slices
