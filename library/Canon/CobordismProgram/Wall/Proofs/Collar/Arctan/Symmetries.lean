import Canon.CobordismGeneral.Generation.Proofs.Exports.ReversedClasses
import Canon.CobordismGeneral.Values.Proofs.FrameChange.LabelReflection
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Band
import Canon.CobordismProgram.Wall.Proofs.Collar.Germ

/-!
# Pieces, reversals and reflections of pullbacks along the arctangent

The pullback along the arctangent carries pieces to pieces, commutes with the reversal of a time
and carries the reflection of a position other than the last one to that of the exchanged
position.  The reversal of a lower time and the reflection of a position other than the first
with a frame vector other than the last keep the collared bordisms with data in the filtration.

## Main results

* `CobordismProgram.Collar.isPiece_arctanStructured`.
* `CobordismProgram.Collar.arctanStructured_timeReversal`, `arctanStructured_frameReflection`.
* `CobordismProgram.Collar.mem_collarFiltration_timeReversal`,
  `mem_collarFiltration_frameReflection`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType CriticalData IsCriticalIn IsFrameChart criticalData)
open CobordismGeneral.Values (timeReversal frameReflection reflectTimes reversePoint reflectSpace
  reflectPoint timeSign timeSign_of_ne spaceSign)
open CobordismLow (Opens.fieldBord Opens.value Local.Index)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

variable {n m m' : ℕ} {k k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}

/-- A pullback of a piece is a piece of the pullback. -/
theorem isPiece_arctanStructured {i : ℕ}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
    {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (hσ : IsInBand σ.family) (hτ : IsInBand τ.family) (h : CobordismLow.Stage.IsPiece i σ τ c) :
    CobordismLow.Stage.IsPiece i (arctanStructured σ hσ) (arctanStructured τ hτ) c where
  mem_total p hp :=
    (Set.ext_iff.1 (total_arctanFamily σ.family hσ) (p.1, c p.2)).2
      (h.mem_total (arctanPoint n p) ((Set.ext_iff.1 (total_arctanFamily τ.family hτ) p).1 hp))
  eventually p hp := by
    filter_upwards [(continuous_arctanPoint.tendsto p).eventually
      (h.eventually _ ((Set.ext_iff.1 (total_arctanFamily τ.family hτ) p).1 hp))] with q hq hq'
    exact (Set.ext_iff.1 (total_arctanFamily τ.family hτ) q).2
      (hq ((Set.ext_iff.1 (total_arctanFamily σ.family hσ) (q.1, c q.2)).1 hq'))
  value_eq p hp := congrArg ((labelType (n + 1)).map (tanRate n (p.1.1 0)))
    (h.value_eq _ _)
  pullback := h.pullback
  span := h.span

section Commute

variable {d : Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
  {z : ((Opens.fieldBord (labelType (n + 1))).obj d).obj l}

/-- Pulling back commutes with the reversal of a time. -/
theorem arctanStructured_timeReversal (i : Fin (n + 1))
    (h : IsInBand (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family)
    (h' : IsInBand (((timeReversal i).app d).app l z :
      StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family) :
    arctanStructured (((timeReversal i).app d).app l z :
        StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) h' =
      ((timeReversal i).app d).app l (arctanStructured
        (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) h) := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun _ ↦ rfl))
    fun p _ _ ↦ Prod.ext (funext fun r ↦ ?_) ?_
  · exact rfl
  · exact rfl

/-- The reflections of exchanged positions correspond. -/
theorem reflectSpace_arctanPlace {j : ℕ} (hj : j ≠ n + 1) (x : Bordism.Ambient (n + 1)) :
    reflectSpace (n + 1) j (arctanPlace n x) =
      arctanPlace n (reflectSpace (n + 1) (Equiv.swap 0 (n + 1) j) x) := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  have hs : ∀ r, spaceSign j r = spaceSign (Equiv.swap 0 (n + 1) j) (Equiv.swap 0 (n + 1) r) :=
    fun r ↦ by simp [spaceSign]
  have h0 : spaceSign (Equiv.swap 0 (n + 1) j) 0 = 1 := if_neg fun e ↦ hj (by
    simpa using (congrArg (Equiv.swap 0 (n + 1)) e).symm)
  by_cases hr : Equiv.swap 0 (n + 1) r = 0
  · simp [arctanPlace, hs r, hr, h0]
  · simp [arctanPlace, hs r, hr]

/-- Pulling back carries a reflection to that of the exchanged position. -/
theorem arctanStructured_frameReflection {j : ℕ} (hj : j ≠ n + 1) (r : Fin (n + 1))
    (h : IsInBand (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family)
    (h' : IsInBand (((frameReflection j r).app d).app l z :
      StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family) :
    arctanStructured (((frameReflection j r).app d).app l z :
        StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) h' =
      ((frameReflection (Equiv.swap 0 (n + 1) j) r).app d).app l (arctanStructured
        (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) h) := by
  set j' := Equiv.swap 0 (n + 1) j
  have hpt : ∀ p : Point (n + 1) l.unop.len,
      arctanPoint n (reflectPoint j' p) = reflectPoint j (arctanPoint n p) := fun p ↦
    Prod.ext (reflectSpace_arctanPlace hj p.1).symm rfl
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext
    (Eq.trans
      (b := (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family.intervals)
      rfl rfl)
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · show reflectPoint j (arctanPoint n p) ∈
        (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family.part β ↔
      arctanPoint n (reflectPoint j' p) ∈
        (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _).family.part β
    rw [hpt]
  · have h0 : spaceSign j' 0 = 1 := if_neg fun e ↦ hj (by
      simpa [j'] using (congrArg (Equiv.swap 0 (n + 1)) e).symm)
    have key : ∀ e, tanRate n (p.1.1 0) (reflectSpace (n + 1) j e) =
        reflectSpace (n + 1) j' (tanRate n ((reflectPoint j' p).1.1 0) e) := fun e ↦ by
      refine Prod.ext (funext fun i ↦ ?_) rfl
      have hs : spaceSign j (Equiv.swap 0 (n + 1) i) = spaceSign j' i := by
        simp [spaceSign, j', Equiv.swap_apply_eq_iff]
      have hy : (reflectPoint j' p).1.1 0 = p.1.1 0 := by simp [reflectPoint, h0]
      rw [hy]
      rcases eq_or_ne i 0 with rfl | hi
      · simp [tanRate, Fold.positionLinear_apply, ← hs]
        ring
      · simp [tanRate, Fold.positionLinear_apply, hi, hs]
    let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
    have hmem : reflectPoint j (arctanPoint n p) ∈ σ.family.total :=
      (CobordismGeneral.Values.mem_total_reflectFamily j).1
        ((Set.ext_iff.1 (total_arctanFamily _ h') p).1 hp)
    have hval : ∀ q (hq : q ∈ σ.family.total), q = reflectPoint j (arctanPoint n p) →
        Opens.value σ ⟨q, hq⟩ = Opens.value σ ⟨_, hmem⟩ := by
      rintro q _ rfl
      rfl
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · show tanRate n _ (timeSign r i • reflectSpace (n + 1) j
        ((Opens.value σ ⟨_, hmem⟩).1 i)) = timeSign r i • reflectSpace (n + 1) j'
          (tanRate n _ ((Opens.value σ ⟨arctanPoint n (reflectPoint j' p), _⟩).1 i))
      rw [hval _ _ (hpt p), map_smul, key]
    · show (fun i ↦ CobordismGeneral.Values.flipCoord r ((Opens.value σ ⟨_, hmem⟩).2 i)) =
        fun i ↦ CobordismGeneral.Values.flipCoord r
          ((Opens.value σ ⟨arctanPoint n (reflectPoint j' p), _⟩).2 i)
      rw [hval _ _ (hpt p)]

end Commute

section Classes

variable {d : Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
  {z : ((Opens.fieldBord (labelType (n + 1))).obj d).obj l} {K : ℕ}

/-- **The reversal of a lower time keeps the collared bordisms with data in the filtration.** -/
theorem mem_collarFiltration_timeReversal {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (hz : (collarFiltration n K).Mem z) :
    (collarFiltration n K).Mem (((timeReversal i).app d).app l z) := by
  obtain ⟨hQ, hC⟩ := hz
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
  let τ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ :=
    ((timeReversal i).app d).app l z
  have hmem : ∀ p : Point (n + 1) l.unop.len,
      p ∈ τ.family.total ↔ reversePoint i p ∈ σ.family.total := fun _ ↦
    CobordismGeneral.Values.mem_total_reverseFamily i
  refine ⟨fun p h0 c hc hcrit ↦ ?_,
    { frame_tangent := fun p h0 r ↦ hC.frame_tangent ⟨_, (hmem p.1).1 p.2⟩ h0 r
      frame_normal := fun p h0 ↦ ?_
      product := fun p h0 ↦ ?_ }⟩
  · have hfib : reflectTimes i ⁻¹' fibre τ.family.total p.1.2 =
        fibre σ.family.total (reversePoint i p.1).2 := by
      ext e
      show (reflectTimes i e, p.1.2) ∈ τ.family.total ↔ _
      rw [hmem]
      simp [reversePoint, fibre]
    have h₀ := CobordismGeneral.Generation.isFrameChart_reflectTimes i hc
    rw [show (fun r ↦ reflectTimes i ((Opens.value τ p).1 r)) =
      (Opens.value σ ⟨_, (hmem p.1).1 p.2⟩).1 from
        funext fun r ↦ CobordismGeneral.Values.reflectTimes_reflectTimes i _, hfib] at h₀
    have hlast : (fun ξ ↦ (reflectTimes i (c ξ)).2 (Fin.last n)) =
        fun ξ ↦ (c ξ).2 (Fin.last n) := funext fun ξ ↦ by simp [timeSign_of_ne i hi.symm]
    have hd := CobordismGeneral.CriticalData.isSlopeFree_isInFiltration K _
      (fun v ↦ fderiv ℝ (fun ξ ↦ (c ξ).2) 0 v)
      (hQ ⟨_, (hmem p.1).1 p.2⟩ h0 _ h₀ (hlast ▸ hcrit))
    show CriticalData.IsInFiltration K
      (criticalData c (Opens.value σ ⟨_, (hmem p.1).1 p.2⟩).2)
    simpa [criticalData, timeSign_of_ne i hi.symm] using hd
  · obtain ⟨c, hc, hv⟩ := hC.frame_normal ⟨_, (hmem p.1).1 p.2⟩ h0
    refine ⟨c, hc, ?_⟩
    show reflectTimes i ((Opens.value σ ⟨_, (hmem p.1).1 p.2⟩).1 (Fin.last n)) = _
    rw [hv]
    exact Prod.ext rfl (funext fun _ ↦ by simp)
  · filter_upwards [((CobordismGeneral.Values.continuous_reversePoint i).tendsto p.1).eventually
      (hC.product ⟨_, (hmem p.1).1 p.2⟩ h0)] with q hq
    rw [hmem, hmem]
    refine hq.trans ?_
    have e : reversePoint i ((collarShear n q.1, q.2) : Point (n + 1) l.unop.len) =
        ((collarShear n (reversePoint i q).1, q.2) : Point (n + 1) l.unop.len) := by
      refine Prod.ext (Prod.ext rfl (funext fun r ↦ ?_)) rfl
      rcases eq_or_ne r (Fin.last n) with rfl | hr
      · simp [reversePoint, collarShear, timeSign_of_ne i hi.symm]
      · simp [reversePoint, collarShear, hr]
    rw [e]
    rfl

/-- **The reflection of a position other than the first keeps them.** -/
theorem mem_collarFiltration_frameReflection {j : ℕ} (hj : j ≠ 0) {r : Fin (n + 1)}
    (hr : r ≠ Fin.last n) (hz : (collarFiltration n K).Mem z) :
    (collarFiltration n K).Mem (((frameReflection j r).app d).app l z) := by
  obtain ⟨hQ, hC⟩ := hz
  let σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ := z
  let τ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _ :=
    ((frameReflection j r).app d).app l z
  have hmem : ∀ p : Point (n + 1) l.unop.len,
      p ∈ τ.family.total ↔ reflectPoint j p ∈ σ.family.total := fun _ ↦
    CobordismGeneral.Values.mem_total_reflectFamily j
  have hs : spaceSign j 0 = 1 := if_neg hj.symm
  have h0' : ∀ {p : Point (n + 1) l.unop.len}, p.1.1 0 = 0 → (reflectPoint j p).1.1 0 = 0 :=
    fun h0 ↦ by simp [reflectPoint, h0]
  refine ⟨fun p h0 c hc hcrit ↦ ?_,
    { frame_tangent := fun p h0 i ↦ ?_
      frame_normal := fun p h0 ↦ ?_
      product := fun p h0 ↦ ?_ }⟩
  · let q : σ.family.total := ⟨_, (hmem p.1).1 p.2⟩
    have hfib : reflectSpace (n + 1) j ⁻¹' fibre τ.family.total p.1.2 =
        fibre σ.family.total q.1.2 := by
      ext e
      show (reflectSpace (n + 1) j e, p.1.2) ∈ τ.family.total ↔ _
      rw [hmem]
      simp [reflectPoint, q, fibre]
    have h₀ := CobordismGeneral.Values.isFrameChart_reflect hc j r
    rw [hfib, show (CobordismGeneral.Values.flipVector r fun i ↦ reflectSpace (n + 1) j
        ((Opens.value τ p).1 i)) = (Opens.value σ q).1 from funext fun i ↦ by
      show timeSign r i • reflectSpace (n + 1) j (timeSign r i • reflectSpace (n + 1) j
        ((Opens.value σ q).1 i)) = _
      simp [smul_smul, CobordismGeneral.Values.timeSign_mul_self]] at h₀
    have hcrit₀ : fderiv ℝ (fun ξ ↦ (reflectSpace (n + 1) j
        (c (CobordismGeneral.Values.flipCoord r ξ))).2 (Fin.last n)) 0 = 0 := by
      refine ((CobordismGeneral.Values.flipCoord r).comp_right_fderiv
        (f := fun ξ ↦ (c ξ).2 (Fin.last n)) (x := 0)).trans ?_
      rw [map_zero, hcrit, ContinuousLinearMap.zero_comp]
    have h := CobordismGeneral.Values.isReflectionStable_isInFiltration K r _
      (hQ q (h0' h0) _ h₀ hcrit₀)
    have e := CobordismGeneral.Values.criticalData_reflect (fun ξ ↦ reflectSpace (n + 1) j
      (c (CobordismGeneral.Values.flipCoord r ξ))) (Opens.value σ q).2 j r
    simp only [CobordismGeneral.Values.flipCoord_flipCoord,
      CobordismGeneral.Values.reflectSpace_reflectSpace] at e
    rw [← e] at h
    exact h
  · show (timeSign r i.castSucc • reflectSpace (n + 1) j
      ((Opens.value σ ⟨_, (hmem p.1).1 p.2⟩).1 i.castSucc)).1 0 = 0
    have hv : ((Opens.value σ ⟨_, (hmem p.1).1 p.2⟩).1 i.castSucc).1 0 = 0 :=
      hC.frame_tangent ⟨_, (hmem p.1).1 p.2⟩ (h0' h0) i
    show timeSign r i.castSucc * (spaceSign j 0 *
      ((Opens.value σ ⟨_, (hmem p.1).1 p.2⟩).1 i.castSucc).1 0) = 0
    rw [hv, mul_zero, mul_zero]
  · obtain ⟨c, hc, hv⟩ := hC.frame_normal ⟨_, (hmem p.1).1 p.2⟩ (h0' h0)
    refine ⟨c, hc, ?_⟩
    show timeSign r (Fin.last n) • reflectSpace (n + 1) j
      ((Opens.value σ ⟨_, (hmem p.1).1 p.2⟩).1 (Fin.last n)) = _
    rw [hv, timeSign_of_ne r hr.symm, one_smul]
    refine Prod.ext (funext fun s ↦ ?_) rfl
    rcases eq_or_ne s 0 with rfl | hs'
    · simp [hs]
    · simp [hs']
  · filter_upwards [((CobordismGeneral.Values.continuous_reflectPoint j).tendsto p.1).eventually
      (hC.product ⟨_, (hmem p.1).1 p.2⟩ (h0' h0))] with q hq
    rw [hmem, hmem]
    refine hq.trans ?_
    have e : reflectPoint j ((collarShear n q.1, q.2) : Point (n + 1) l.unop.len) =
        ((collarShear n (reflectPoint j q).1, q.2) : Point (n + 1) l.unop.len) := by
      refine Prod.ext (Prod.ext (funext fun s ↦ ?_) ?_) rfl
      · rcases eq_or_ne s 0 with rfl | hs'
        · simp [reflectPoint, collarShear]
        · simp [reflectPoint, collarShear, hs']
      · simp [reflectPoint, collarShear, hs]
    rw [e]
    rfl

end Classes

end CobordismProgram.Collar
