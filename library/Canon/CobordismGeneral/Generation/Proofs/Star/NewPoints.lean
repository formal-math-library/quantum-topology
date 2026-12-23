import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisClasses
import Canon.CobordismGeneral.Generation.Proofs.Star.Chart
import Canon.CobordismGeneral.Generation.Proofs.Steps.CentreSection
import Canon.CobordismGeneral.Generation.Proofs.Steps.StepParts

/-!
# The new points of a star without births

Along a star in the middle of the step of index `p + 1` no critical point of the fold is
degenerate, so the points whose data are not those of the end of the previous step are the
centres at which the fold is concave: the first points of the pairs.  A star with one of them has
exactly one in each member, continuously in the parameter.

## Main results

* `CobordismGeneral.Generation.BirthChart.not_isCriticalIn_iff`: the new points.
* `CobordismGeneral.Generation.BirthChart.exists_newPoint_section`: one in each member.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation.BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ)
  (hb : ∀ x : σ.family.total, IsCriticalIn (fun J ↦ J.IsBeforeBirths ((p : ℕ) + 1)) σ x)

/-- The concavity of the fold at the time before the last of a point. -/
def concavity (q : Point (j + 2) a.len) : ℝ :=
  iteratedDeriv 2 (fun X ↦ C.profile (X, q.2)) (q.1.2 (Fin.last j).castSucc)

/-- The concavity is continuous. -/
theorem continuous_concavity : Continuous C.concavity := by
  have h : IsSmoothAlongFibres C.profile univ := C.smooth_profile
  unfold concavity
  revert h
  generalize C.profile = μ
  intro h
  exact CobordismLow.Sites.continuous_iteratedDeriv_slice h 2
    (f := fun q : Point (j + 2) a.len ↦ q.1.2 (Fin.last j).castSucc)
    (by fun_prop) (g := Prod.snd) continuous_snd

include hb in
/-- **The new points** of a star in the middle of the step: the centres where the fold is not
convex, which lie over its critical points. -/
theorem not_isCriticalIn_iff (x : σ.family.total) :
    ¬ IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1)) σ x ↔
      IsCentre σ x.1.1 x.1.2 ∧ C.concavity x.1 ≤ 0 := by
  have heq : CriticalData.IsInFiltration (n := j + 2) ((p : ℕ) + 1) = fun J ↦ J.IsAllowed p :=
    funext fun J ↦ propext J.isInFiltration_succ
  obtain ⟨q, hq, hx⟩ : x.1 ∈ (fun q ↦ inclPoint C.size (C.map q, q.2)) '' C.dom := by
    rw [C.isPatch.image_eq]
    exact ⟨trivial, x.2⟩
  have ha : IsCriticalIn (fun J ↦ J.IsAllowed ((p : ℕ) + 1)) σ x := fun c hc hcrit ↦
    (hb x c hc hcrit).isAllowed
  have hiff := C.isPatch.isCriticalIn_isAllowed_iff C.smooth C.axis C.time_last hq hx ha
  have hs : x.1.2 = q.2 := by rw [← hx]; simp [inclPoint_eq]
  have htime : C.concavity x.1 = deriv (deriv (axisRestriction (fun y ↦ C.func (y, q.2)) p))
      (q.1 p) := by
    rw [concavity, iteratedDeriv_succ, iteratedDeriv_one, hs, ← C.time_axis q hq, ← hx]
    simp [inclPoint_eq]
    rfl
  refine ⟨fun hnot ↦ ⟨isCentre_of_not_isCriticalIn hnot, ?_⟩, fun ⟨hc, hle⟩ hold ↦ ?_⟩
  · rw [htime]
    rw [heq] at hnot
    by_contra! hpos
    exact hnot (hiff.2 fun _ _ ↦ hpos)
  · rw [heq] at hold
    obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart σ x).1 hc
    obtain ⟨hax, hg, -⟩ := C.isPatch.axis_criticalData C.smooth C.axis C.time_last hq hx
      (M := coordinateFrame σ C.map q)
      (by
        obtain rfl : x = ⟨_, (C.isPatch.mem_inter hq).2⟩ := Subtype.ext hx.symm
        exact fun i ↦ C.isPatch.fibreDeriv_frame hq i) hc hcrit
    rw [htime] at hle
    exact (hiff.1 hold hax hg).not_ge hle

/-- A centre of a member lies on its fold, at a critical point of the fold. -/
theorem exists_fold_of_isCentre {e : Ambient (j + 2)} {s : Canon.TopologicalSimplex a.len}
    (h : IsCentre σ e s) :
    ∃ X ∈ C.foldSet s, C.axisPoint (X, s) = e ∧ e.2 (Fin.last j).castSucc = X ∧
      deriv (fun Y ↦ C.profile (Y, s)) X = 0 := by
  obtain ⟨X, hX, rfl⟩ := C.mem_foldPoints_iff.1
    (⟨h.1, fun hs ↦ h.2 fun w ↦ (hs w).imp fun e' he ↦
      ⟨he.1, fun r hr ↦ he.2 r ((Fin.le_last _).trans hr)⟩⟩ : e ∈ foldPoints σ.family.total s)
  refine ⟨X, hX, rfl, (C.time_axisPoint hX).1, ?_⟩
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart σ ⟨(_, s), h.1⟩).1 h
  obtain ⟨-, hg, -⟩ := C.isPatch.axis_criticalData C.smooth C.axis C.time_last
    (q := (axisLine p (X, s), s)) hX (x := ⟨_, h.1⟩) (by simp [axisPoint, inclPoint_eq])
    (M := coordinateFrame σ C.map (axisLine p (X, s), s))
    (by
      have he : (⟨(C.axisPoint (X, s), s), h.1⟩ : σ.family.total) =
          ⟨_, (C.isPatch.mem_inter hX).2⟩ := Subtype.ext (by simp [axisPoint, inclPoint_eq])
      intro i
      rw [he]
      exact C.isPatch.fibreDeriv_frame hX i) hc hcrit
  simpa [profile, axisProfile, axisLine] using hg

include C hb in
/-- **One new point in each member.** A star in the middle of the step with a new point has
exactly one in each member, continuously in the parameter. -/
theorem exists_newPoint_section {x₀ : σ.family.total}
    (h₀ : ¬ IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1)) σ x₀) :
    ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient (j + 2), Continuous c ∧
      ∀ q : Point (j + 2) a.len, (∃ h : q ∈ σ.family.total,
        ¬ IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1)) σ ⟨q, h⟩) ↔ q.1 = c q.2 := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have hnd : ∀ z ∈ axisSet C.dom (axisLine p),
      deriv (fun y ↦ C.profile (y, z.2)) z.1 = 0 →
        iteratedDeriv 2 (fun y ↦ C.profile (y, z.2)) z.1 ≠ 0 := fun z hz hg ↦ by
    let x : σ.family.total := ⟨_, (C.isPatch.mem_inter hz).2⟩
    have h := (C.isPatch.isCriticalIn_isBeforeBirths_iff C.smooth C.axis C.time_last hz (x := x)
      rfl fun c hc hcrit ↦ (hb x c hc hcrit).isAllowed).1 (hb x) (by simp [axisLine])
      (by simpa [profile, axisProfile, axisLine] using hg)
    simpa [iteratedDeriv_succ, iteratedDeriv_one, profile, axisProfile, axisLine] using h
  rcases C.isFoldCurve.criticalPoints_dichotomy C.isStarFold hnd with hno | htwo
  · obtain ⟨X, hX, -, -, hg⟩ := C.exists_fold_of_isCentre (isCentre_of_not_isCriticalIn h₀)
    exact absurd hg (hno _ hX)
  -- the new points of a member
  let S : Set (Point (j + 2) a.len) :=
    {q | IsCentre σ q.1 q.2} ∩ {q | C.concavity q ≤ 0}
  have hS : IsCompact S :=
    (isCompact_centres σ).inter_right (isClosed_le C.continuous_concavity continuous_const)
  have hiff : ∀ q : Point (j + 2) a.len, (∃ h : q ∈ σ.family.total,
      ¬ IsCriticalIn (CriticalData.IsInFiltration ((p : ℕ) + 1)) σ ⟨q, h⟩) ↔ q ∈ S := fun q ↦
    ⟨fun ⟨h, hq⟩ ↦ (C.not_isCriticalIn_iff hb ⟨q, h⟩).1 hq,
      fun hq ↦ ⟨hq.1.1, (C.not_isCriticalIn_iff hb ⟨q, hq.1.1⟩).2 hq⟩⟩
  have hex : ∀ s, ∃ e, (e, s) ∈ S := fun s ↦ by
    obtain ⟨c₁, c₂, -, hc₁, -, hd, -, hneg, -⟩ := htwo s
    let x : σ.family.total := ⟨_, (C.isPatch.mem_inter hc₁).2⟩
    refine ⟨C.axisPoint (c₁, s), (hiff _).1 ⟨?_, fun hold ↦ ?_⟩⟩
    · have := x.2
      simp only [x, inclPoint_eq] at this
      simpa [axisPoint, inclPoint_eq] using this
    · have heq : CriticalData.IsInFiltration (n := j + 2) ((p : ℕ) + 1) =
          fun J ↦ J.IsAllowed p := funext fun J ↦ propext J.isInFiltration_succ
      rw [heq] at hold
      have := (C.isPatch.isCriticalIn_isAllowed_iff C.smooth C.axis C.time_last hc₁
        (x := ⟨(C.axisPoint (c₁, s), s), _⟩) (by simp [axisPoint, inclPoint_eq])
        fun c hc hcrit ↦ (hb _ c hc hcrit).isAllowed).1 hold (by simp [axisLine])
        (by simpa [profile, axisProfile, axisLine] using hd)
      have h2 : iteratedDeriv 2 (fun y ↦ C.profile (y, s)) c₁ =
          deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p)) c₁ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        rfl
      rw [h2] at hneg
      simp only [axisLine, Pi.single_eq_same] at this
      linarith
  have huniq : ∀ e e' s, (e, s) ∈ S → (e', s) ∈ S → e = e' := by
    intro e e' s he he'
    obtain ⟨c₁, c₂, -, -, -, -, -, -, hpos, hall⟩ := htwo s
    have key : ∀ e, (e, s) ∈ S → e = C.axisPoint (c₁, s) := fun e he ↦ by
      obtain ⟨X, -, heq, hX, hg⟩ := C.exists_fold_of_isCentre he.1
      rcases hall X hg with rfl | rfl
      · exact heq.symm
      · have hle : C.concavity (e, s) ≤ 0 := he.2
        rw [concavity, hX] at hle
        exact absurd hle hpos.not_ge
    rw [key e he, key e' he']
  choose c hc using hex
  refine ⟨c, continuous_iff_isClosed.2 fun A hA ↦ ?_, fun q ↦ (hiff q).trans
    ⟨fun hq ↦ huniq _ _ _ hq (hc q.2), fun hq ↦ by
      have := hc q.2
      rwa [← hq] at this⟩⟩
  have he : c ⁻¹' A = Prod.snd '' (S ∩ Prod.fst ⁻¹' A) := by
    ext s
    refine ⟨fun hs ↦ ⟨(c s, s), ⟨hc s, hs⟩, rfl⟩, ?_⟩
    rintro ⟨q, ⟨hq, hqA⟩, rfl⟩
    exact (huniq _ _ _ hq (hc q.2) ▸ hqA : c q.2 ∈ A)
  rw [he]
  exact ((hS.inter_right (hA.preimage continuous_fst)).image continuous_snd).isClosed

end CobordismGeneral.Generation.BirthChart
