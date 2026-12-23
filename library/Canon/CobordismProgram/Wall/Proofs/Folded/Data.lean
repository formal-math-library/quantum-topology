import Canon.CobordismProgram.Strata.Proofs.Excision.WallRegions
import Canon.CobordismProgram.Wall.Proofs.Folded.WallCharts

/-!
# Critical data of the last time on a wall

A wall of a member in dimension `n + 2` is moved to the ambient space of dimension `n + 1` by
taking its first time for the first position, which vanishes on it.  Its frame is the first
`n + 1` vectors of the frame, moved along the last one into the wall, and its label is the label
restricted to them.  A condition on critical data in dimension `n + 1` so gives, with any
continuous reading of the labels, a condition at the points of labelled bordisms of dimension
`n + 2`: at the points of the wall the last vector points
to the positive side, and the critical points of the last time on the wall have data in it.

## Main definitions

* `CobordismProgram.Folded.wallPlace`, `wallLift`: the two linear maps.
* `CobordismProgram.Folded.wallFrame`, `wallLabel`: the frame and the label of the wall.
* `CobordismProgram.Folded.IsWallCriticalIn w Q`: the condition, labels being read by `w`.

## Main results

* `CobordismProgram.Folded.isPointProperty_isWallCriticalIn`: it is a point property for open `Q`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismGeneral (labelType CriticalData IsFrameChart IsOpenCondition criticalData)
open CobordismLow.Opens (value)
open CobordismLow.Tower (PointProperty IsPointProperty)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Folded

variable {n : ℕ}

/-- A place of the wall read in one dimension less: the first time becomes the first position. -/
def wallPlace (n : ℕ) : Ambient (n + 1) →L[ℝ] Ambient n where
  toFun e := (Function.update e.1 0 (e.2 0), Fin.tail e.2)
  map_add' e e' := Prod.ext (funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | h <;> simp_all) (funext fun _ ↦ rfl)
  map_smul' c e := Prod.ext (funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | h <;> simp_all) (funext fun _ ↦ rfl)
  cont := ((continuous_fst (X := ℕ → ℝ) (Y := Fin (n + 1) → ℝ)).update 0
      ((continuous_apply 0).comp continuous_snd)).prodMk
    (continuous_pi fun i : Fin n ↦ (continuous_apply i.succ).comp continuous_snd)

/-- The place of the wall over a place in one dimension less. -/
def wallLift (n : ℕ) : Ambient n →L[ℝ] Ambient (n + 1) where
  toFun e := (Function.update e.1 0 0, Fin.cons (e.1 0) e.2)
  map_add' e e' := Prod.ext (funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | h <;> simp_all) (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  map_smul' c e := Prod.ext (funext fun j ↦ by
    rcases eq_or_ne j 0 with rfl | h <;> simp_all) (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
  cont := (continuous_fst.update 0 continuous_const).prodMk (continuous_pi fun i ↦ by
    induction i using Fin.cases with
    | zero =>
      exact ((continuous_apply 0).comp (continuous_fst (X := ℕ → ℝ) (Y := Fin n → ℝ)) :)
    | succ i => exact ((continuous_apply i).comp (continuous_snd (X := ℕ → ℝ)
        (Y := Fin n → ℝ)) :))

/-- The place in the wall in coordinates. -/
theorem wallPlace_apply (e : Ambient (n + 1)) :
    wallPlace n e = (Function.update e.1 0 (e.2 0), Fin.tail e.2) :=
  rfl

/-- The lift from the wall in coordinates. -/
theorem wallLift_apply (e : Ambient n) :
    wallLift n e = (Function.update e.1 0 0, Fin.cons (e.1 0) e.2) :=
  rfl

/-- The lift is a section. -/
theorem wallPlace_wallLift (e : Ambient n) : wallPlace n (wallLift n e) = e := by
  simp [wallPlace_apply, wallLift_apply]

/-- On the wall the two maps are inverse. -/
theorem wallLift_wallPlace {e : Ambient (n + 1)} (h : e.1 0 = 0) :
    wallLift n (wallPlace n e) = e := by
  simp [wallPlace_apply, wallLift_apply, ← h]

/-- The lift lies on the wall. -/
theorem fst_wallLift_zero (e : Ambient n) : (wallLift n e).1 0 = 0 := by
  simp [wallLift_apply]

/-- The points of the wall of a set of points, read in one dimension less. -/
def wallSet {l : ℕ} (M : Set (Point (n + 1) l)) : Set (Point n l) :=
  (fun q ↦ (wallLift n q.1, q.2)) ⁻¹' M

/-- The frame of the wall: the first vectors moved along the last one into the wall. -/
def wallFrame (v : Fin (n + 1) → Ambient (n + 1)) (j : Fin n) : Ambient n :=
  wallPlace n (v j.castSucc - ((v j.castSucc).1 0 / (v (Fin.last n)).1 0) • v (Fin.last n))

/-- The label of the wall: the first covectors on the first vectors. -/
def wallLabel (a : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin n) : ℝ :=
  a i.castSucc j.castSucc

/-- The label of the wall depends continuously on the label. -/
theorem continuous_wallLabel : Continuous (wallLabel (n := n)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply j.castSucc).comp (continuous_apply i.castSucc)

/-- The frame of the wall lifts to the moved vectors. -/
theorem wallLift_wallFrame {v : Fin (n + 1) → Ambient (n + 1)}
    (h : (v (Fin.last n)).1 0 ≠ 0) (j : Fin n) :
    wallLift n (wallFrame v j) =
      v j.castSucc - ((v j.castSucc).1 0 / (v (Fin.last n)).1 0) • v (Fin.last n) :=
  wallLift_wallPlace (by simp [h])

/-- The frame of the wall is independent. -/
theorem linearIndependent_wallFrame {v : Fin (n + 1) → Ambient (n + 1)}
    (h : (v (Fin.last n)).1 0 ≠ 0) (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (wallFrame v) := by
  refine LinearIndependent.of_comp (wallLift n).toLinearMap (Fintype.linearIndependent_iff.2
    fun g hg i ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, wallLift_wallFrame h, smul_sub,
    Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at hg
  have h' := Fintype.linearIndependent_iff.1 hv (Fin.snoc g
    (-∑ j, g j * ((v j.castSucc).1 0 / (v (Fin.last n)).1 0))) (by
      simpa [Fin.sum_univ_castSucc, neg_smul, ← sub_eq_add_neg] using hg) i.castSucc
  simpa using h'

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {w : L' → L}

/-- At the points of the wall the last vector points to the positive side, and every critical
point of the last time on the wall has data in `Q`, the label being read by `w`. -/
def IsWallCriticalIn (w : L' → L) (Q : CriticalData (n + 1) L → Prop) :
    PointProperty (labelType (n + 2) L') :=
  fun _ _ _ x p ↦ p.1.1.1 0 = 0 →
    0 < ((value x p).1 (Fin.last (n + 1))).1 0 ∧
      ∀ c, IsFrameChart (wallLift (n + 1) ⁻¹' fibre x.family.total p.1.2) (wallPlace (n + 1) p.1.1)
        (wallFrame (value x p).1) c → fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 →
          Q (criticalData c (w (value x p).2))

variable {Q : CriticalData (n + 1) L → Prop}

omit [TopologicalSpace L] in
/-- More data allow more points. -/
theorem IsWallCriticalIn.mono {Q' : CriticalData (n + 1) L → Prop} (hQ : ∀ J, Q J → Q' J) {m : ℕ}
    {k : Fin (n + 2) → ℕ} {a : SimplexCategory}
    {x : StructuredFamily (fieldStructure (labelType (n + 2) L')) m k a} {p : x.family.total}
    (h : IsWallCriticalIn w Q x p) : IsWallCriticalIn w Q' x p :=
  fun h0 ↦ ⟨(h h0).1, fun c hc hcrit ↦ hQ _ ((h h0).2 c hc hcrit)⟩

/-- **Open conditions on the data of the wall are point properties.** -/
theorem isPointProperty_isWallCriticalIn (hw : Continuous w) (hQ : IsOpenCondition Q) :
    IsPointProperty (IsWallCriticalIn w Q) where
  congr {m m' k k' a b σ τ p q} h := by
    obtain ⟨⟨e, s⟩, hp⟩ := p
    obtain ⟨⟨e', s'⟩, hq⟩ := q
    obtain rfl : e' = e := h.fst_eq
    have hv : value τ ⟨(e', s'), hq⟩ = value σ ⟨(e', s), hp⟩ := h.value_eq e' hq hp
    refine imp_congr_ctx Iff.rfl fun h0 ↦ ?_
    rw [hv]
    refine and_congr Iff.rfl (forall_congr' fun c ↦ imp_congr_left ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩) <;>
      refine { hc with eventually_mem := ?_ } <;>
    · have ht : Tendsto (fun ξ ↦ wallLift (n + 1) (c ξ)) (𝓝 0) (𝓝 e') := by
        have := (wallLift (n + 1)).continuous.continuousAt.comp hc.continuousAt
        rwa [ContinuousAt, Function.comp_apply, hc.apply_zero, wallLift_wallPlace h0] at this
      filter_upwards [hc.eventually_mem, ht.eventually h.mem_iff] with ξ hξ hiff
      first
        | exact hiff.1 hξ
        | exact hiff.2 hξ
  isOpen {_ _ a} x := by
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    by_cases h0 : p.1.1.1 0 = 0
    swap
    · exact (((isOpen_ne_fun (by fun_prop) continuous_const :
        IsOpen {q : x.family.total | q.1.1.1 0 ≠ 0})).eventually_mem h0).mono
          fun q hq h ↦ absurd h hq
    obtain ⟨hpos, hcrit⟩ := hp h0
    -- near the point the wall is a family of submanifolds with a frame
    have hheight : Continuous fun q : x.family.total ↦
        ((value x q).1 (Fin.last (n + 1))).1 0 :=
      ((continuous_apply 0).comp continuous_fst).comp ((continuous_apply (Fin.last (n + 1))).comp
        (continuous_fst.comp
          (x.str : TangentField (labelType (n + 2) L') x.family.total).continuous_value))
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (isOpen_lt continuous_const hheight)
    have hOmem : ∀ q : x.family.total, q.1 ∈ O ↔ 0 < ((value x q).1 (Fin.last (n + 1))).1 0 :=
      fun q ↦ Set.ext_iff.1 hOeq q
    obtain ⟨N₀, hchart⟩ := x.family.isBordismFamily_total.exists_chart_le
    obtain ⟨hN, hfam⟩ := hchart (N₀ + 1) N₀.le_succ
    set N := N₀ + 1 with hNdef
    let M : Set (Point (n + 1) a.len) := wallSet (x.family.total ∩ O)
    have hNM : ∀ q ∈ M, ∀ j, N ≤ j → q.1.1 j = 0 := fun q hq j hj ↦ by
      simpa [wallLift_apply, show j ≠ 0 by omega] using hN _ hq.1 j hj
    let Ψ : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin (n + 2) → ℝ) :=
      (projLinear (n + 2) N).comp ((wallLift (n + 1)).comp (inclLinear (n + 1) N))
    have hpt : ∀ q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex a.len,
        inclPoint N (Ψ q.1, q.2) = (wallLift (n + 1) (inclPoint N q).1, q.2) := fun q ↦ by
      rw [inclPoint_eq q]
      refine inclPoint_projLinear (p := ((wallLift (n + 1) (inclLinear (n + 1) N q.1), q.2) :
        Point (n + 2) a.len)) fun j hj ↦ ?_
      simp [wallLift_apply, inclLinear, not_lt.2 hj, show j ≠ 0 by omega]
    obtain ⟨hsub, htan⟩ := hfam.preimage_transverse (d' := n + 1) continuous_id
      ((hO.preimage (continuous_inclPoint N)).preimage
        ((Ψ.continuous.comp continuous_fst).prodMk continuous_snd))
      (IsSmoothAlongFibres.of_contDiff (g := Ψ) Ψ.contDiff) (by simp; omega) fun q hqO hqM ↦ by
        let r : x.family.total := ⟨inclPoint N (Ψ q.1, q.2), hqM⟩
        have hr := (hOmem r).1 hqO
        have hvec := ((x.str : TangentField _ x.family.total).isAdmissible r).2 (Fin.last (n + 1))
        rw [show verticalTangent x.family.total r.1 = _ from verticalTangent_inclPoint hN _] at hvec
        obtain ⟨e, he, hev⟩ := hvec
        have he0 : e.1 0 ≠ 0 := by
          have := congrArg (fun u : Ambient (n + 2) ↦ u.1 0) hev
          simp [inclLinear, hNdef] at this
          exact this ▸ hr.ne'
        refine eq_top_iff.2 fun w _ ↦ Submodule.mem_sup.2 ⟨w - (w.1 0 / e.1 0) • e, ?_,
          (w.1 0 / e.1 0) • e, Submodule.smul_mem _ _ he, sub_add_cancel _ _⟩
        have hfix : ∀ u : (Fin N → ℝ) × (Fin (n + 2) → ℝ), u.1 0 = 0 →
            u ∈ LinearMap.range Ψ.toLinearMap := fun u hu ↦ ⟨(projLinear (n + 1) N)
              (wallPlace (n + 1) (inclLinear (n + 2) N u)), by
            show projLinear (n + 2) N (wallLift (n + 1) (inclLinear (n + 1) N (projLinear (n + 1) N
              (wallPlace (n + 1) (inclLinear (n + 2) N u))))) = u
            have : inclLinear (n + 1) N (projLinear (n + 1) N
                (wallPlace (n + 1) (inclLinear (n + 2) N u))) =
                wallPlace (n + 1) (inclLinear (n + 2) N u) := by
              refine Prod.ext (funext fun j ↦ ?_) rfl
              by_cases hj : j < N <;>
                simp [inclLinear, projLinear, wallPlace_apply, hj, Function.update_apply]
              intro hj0
              omega
            rw [this, wallLift_wallPlace (by simpa [inclLinear, hNdef] using hu),
              projLinear_inclLinear]⟩
        rw [show fibreDeriv (fun y ↦ Ψ y.1) q = Ψ from Ψ.fderiv]
        exact hfix _ (by simp [he0])
    have hset : inclPoint N ⁻¹' M = ((fun q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) ×
        TopologicalSimplex a.len ↦ ((Ψ ∘ Prod.fst) q, q.2)) ⁻¹' (inclPoint N ⁻¹' O)) ∩
        (fun q ↦ (Ψ q.1, id q.2)) ⁻¹' (inclPoint N ⁻¹' x.family.total) := by
      ext q
      show (wallLift (n + 1) (inclPoint N q).1, q.2) ∈ x.family.total ∩ O ↔ _
      rw [← hpt]
      exact and_comm
    have hfamM : IsFibrewiseSubmanifold (n + 1) (inclPoint N ⁻¹' M) := hset ▸ hsub
    let lift : M → x.family.total := fun q ↦ ⟨(wallLift (n + 1) q.1.1, q.1.2), q.2.1⟩
    have hlift : Continuous lift :=
      (((wallLift (n + 1)).continuous.comp continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd).subtype_mk _
    have hval : Continuous fun q : x.family.total ↦ value x q :=
      (x.str : TangentField (labelType (n + 2) L') x.family.total).continuous_value
    let v : M → Fin (n + 1) → Ambient (n + 1) := fun q ↦ wallFrame (value x (lift q)).1
    let lab : M → L := fun q ↦ w (value x (lift q)).2
    have hpoint : ∀ q : M, 0 < ((value x (lift q)).1 (Fin.last (n + 1))).1 0 := fun q ↦
      (hOmem _).1 q.2.2
    have hv : Continuous v := continuous_pi fun j ↦ (wallPlace (n + 1)).continuous.comp <| by
      have hc : ∀ i, Continuous fun q : M ↦ (value x (lift q)).1 i := fun i ↦
        (continuous_apply i).comp (continuous_fst.comp (hval.comp hlift))
      exact (hc _).sub ((((continuous_apply 0).comp continuous_fst).comp (hc _)).div
        (((continuous_apply 0).comp continuous_fst).comp (hc _)) (fun q ↦ (hpoint q).ne')
        |>.smul (hc _))
    have hlab : Continuous lab := hw.comp (continuous_snd.comp (hval.comp hlift))
    have hvtan : ∀ q i, v q i ∈ verticalTangent M q.1 := fun q i ↦ by
      obtain ⟨q₀, hq₀⟩ := exists_inclPoint (hNM q.1 q.2)
      have hadm := (x.str : TangentField _ x.family.total).isAdmissible (lift q)
      have hu : wallLift (n + 1) (v q i) ∈ verticalTangent x.family.total (lift q).1 := by
        rw [wallLift_wallFrame (hpoint q).ne']
        exact Submodule.sub_mem _ (hadm.2 _) (Submodule.smul_mem _ _ (hadm.2 _))
      have hq₀' : q₀ ∈ inclPoint N ⁻¹' M := (congrArg (· ∈ M) hq₀).mpr q.2
      rw [show (lift q).1 = inclPoint N (Ψ q₀.1, q₀.2) by
        rw [hpt]
        show ((wallLift (n + 1) q.1.1, q.1.2) : Point (n + 2) a.len) = _
        rw [← hq₀]
        rfl, verticalTangent_inclPoint hN] at hu
      rw [← hq₀, verticalTangent_inclPoint hNM, hset, htan q₀ (hset ▸ hq₀'),
        show fibreDeriv (fun y ↦ Ψ y.1) q₀ = Ψ from Ψ.fderiv]
      obtain ⟨e, he, hev⟩ := hu
      have hvN : inclLinear (n + 1) N (projLinear (n + 1) N (v q i)) = v q i := by
        refine Prod.ext (funext fun j ↦ ?_) rfl
        by_cases hj : j < N
        · simp [inclLinear, projLinear, hj]
        · have := congrFun (congrArg Prod.fst hev) j
          simpa [inclLinear, wallLift_apply, hj, show j ≠ 0 by omega] using this
      refine ⟨projLinear (n + 1) N (v q i), ?_, hvN⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have heq : Ψ (projLinear (n + 1) N (v q i)) = e := by
        show projLinear (n + 2) N (wallLift (n + 1) (inclLinear (n + 1) N _)) = e
        rw [hvN, ← hev]
        exact projLinear_inclLinear e
      rw [show (Ψ : _ →ₗ[ℝ] _) (projLinear (n + 1) N (v q i)) = e from heq]
      exact he
    have hopen := isOpen_setOf_chartsIn hNM hfamM hv hlab
      (fun q ↦ linearIndependent_wallFrame (hpoint q).ne'
        ((x.str : TangentField _ x.family.total).isAdmissible (lift q)).1) hvtan hQ
    -- charts of the wall see only the open part
    have hagree : ∀ q : M, ChartsIn Q v lab q ↔ ∀ c, IsFrameChart
        (wallLift (n + 1) ⁻¹' fibre x.family.total q.1.2) q.1.1 (v q) c →
          fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (lab q)) := fun q ↦ by
      refine forall_congr' fun c ↦ imp_congr_left ⟨fun hc ↦ { hc with
        eventually_mem := hc.eventually_mem.mono fun ξ hξ ↦ hξ.1 }, fun hc ↦ ?_⟩
      have hnear : ∀ᶠ ξ in 𝓝 (0 : Fin (n + 1) → ℝ),
          ((wallLift (n + 1) (c ξ), q.1.2) : Point (n + 2) a.len) ∈ O :=
        (((wallLift (n + 1)).continuous.continuousAt.comp hc.continuousAt).prodMk
          continuousAt_const).preimage_mem_nhds (hO.mem_nhds (by
            simpa [hc.apply_zero] using q.2.2))
      exact { hc with eventually_mem := hc.eventually_mem.and hnear }
    have hpM : ((wallPlace (n + 1) p.1.1, p.1.2) : Point (n + 1) a.len) ∈ M := by
      show (wallLift (n + 1) (wallPlace (n + 1) p.1.1), p.1.2) ∈ x.family.total ∩ O
      rw [wallLift_wallPlace h0]
      exact ⟨p.2, (hOmem p).2 hpos⟩
    have hlift₀ : lift ⟨_, hpM⟩ = p := Subtype.ext (Prod.ext (wallLift_wallPlace h0) rfl)
    have hp' : ChartsIn Q v lab ⟨_, hpM⟩ := (hagree _).2 fun c hc hcr ↦ by
      simp only [v, lab, hlift₀] at hc ⊢
      exact hcrit c hc hcr
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen
    have hpU : ((wallPlace (n + 1) p.1.1, p.1.2) : Point (n + 1) a.len) ∈ U :=
      (Set.ext_iff.1 hUeq ⟨_, hpM⟩).2 hp'
    have hplace : Continuous fun q : x.family.total ↦
        ((wallPlace (n + 1) q.1.1, q.1.2) : Point (n + 1) a.len) :=
      ((wallPlace (n + 1)).continuous.comp continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd
    filter_upwards [(hU.preimage hplace).mem_nhds hpU,
      hheight.continuousAt.eventually_const_lt hpos] with q hqU hqpos hq0
    have hqM : ((wallPlace (n + 1) q.1.1, q.1.2) : Point (n + 1) a.len) ∈ M := by
      show (wallLift (n + 1) (wallPlace (n + 1) q.1.1), q.1.2) ∈ x.family.total ∩ O
      rw [wallLift_wallPlace hq0]
      exact ⟨q.2, (hOmem q).2 hqpos⟩
    have hq' := (hagree ⟨_, hqM⟩).1 ((Set.ext_iff.1 hUeq ⟨_, hqM⟩).1 hqU)
    have hliftq : lift ⟨_, hqM⟩ = q := Subtype.ext (Prod.ext (wallLift_wallPlace hq0) rfl)
    simp only [v, lab, hliftq] at hq'
    exact ⟨hqpos, hq'⟩

end CobordismProgram.Folded
