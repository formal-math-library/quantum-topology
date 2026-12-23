import Canon.CobordismProgram.Wall.Proofs.Planar.GraphBordisms
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimeProjection
import Mathlib.Analysis.Convex.Topology

/-!
# Sheets are graphs over the box

A bordism with frames whose times are independent at each point and whose points are determined by
their times and parameters is a sheet.  The times and parameters of each part form an open and
closed subset of the connected box, so only one part is not empty, and it is the graph of a map
over the whole box, smooth along the times.  So the sheet is the bordism of these graph data.

## Main definitions

* `CobordismProgram.Walls.Planar.sheetLabel σ`: the label of the part which is not empty.
* `CobordismProgram.Walls.Planar.sheetMap x₀ σ`, `sheetTimes e σ`: positions and times over the
  box, with default values where there is no point.
* `CobordismProgram.Walls.Planar.IsSheet.data`: the graph data of a sheet.

## Main results

* `CobordismProgram.Walls.Planar.isPreconnected_box`, `exists_timeParam_eq`.
* `CobordismProgram.Walls.Planar.IsSheet.bordism_data`: a sheet is the bordism of its data.
* `CobordismProgram.Walls.Planar.IsSheet.sheetValues_reindex`, `sheetLabel_reindex`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow (Opens.value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

variable {n m l : ℕ} {k : Fin n → ℕ}

/-- The box of a grid is preconnected. -/
theorem isPreconnected_box (I : IntervalGrid k l) : _root_.IsPreconnected I.box := by
  have hΔ : PreconnectedSpace (TopologicalSimplex l) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (l + 1))).isPreconnected
  let ψ : (Fin n → ℝ) × TopologicalSimplex l → (Fin n → ℝ) × TopologicalSimplex l := fun x ↦
    (fun i ↦ (1 - x.1 i) * (I i).lo 0 x.2 + x.1 i * (I i).hi (Fin.last _) x.2, x.2)
  have hψ : Continuous ψ := by
    refine (continuous_pi fun i ↦ ?_).prodMk continuous_snd
    have := (I i).continuous_lo 0
    have := (I i).continuous_hi (Fin.last _)
    fun_prop
  have h := ((isPreconnected_univ_pi fun _ : Fin n ↦ isPreconnected_Ioo (a := (0 : ℝ))
      (b := 1)).prod
    hΔ.isPreconnected_univ).image ψ hψ.continuousOn
  have e : ψ '' ((univ.pi fun _ ↦ Ioo 0 1) ×ˢ univ) = I.box := by
    refine Subset.antisymm ?_ fun q hq ↦ ?_
    · rintro _ ⟨⟨x, s⟩, ⟨hx, -⟩, rfl⟩ i
      have hlt : (I i).lo 0 s < (I i).hi (Fin.last _) s :=
        ((I i).lo_lt_hi 0 s).trans_le ((I i).monotone_hi s (Fin.le_last 0))
      have := hx i (mem_univ i)
      constructor <;> simp only [ψ] <;> nlinarith [this.1, this.2]
    · have hlt : ∀ i, 0 < (I i).hi (Fin.last _) q.2 - (I i).lo 0 q.2 := fun i ↦ by
        linarith [(hq i).1, (hq i).2]
      refine ⟨(fun i ↦ (q.1 i - (I i).lo 0 q.2) /
        ((I i).hi (Fin.last _) q.2 - (I i).lo 0 q.2), q.2), ⟨fun i _ ↦ ?_, mem_univ _⟩, ?_⟩
      · refine ⟨div_pos (by linarith [(hq i).1]) (hlt i), ?_⟩
        rw [div_lt_one (hlt i)]
        linarith [(hq i).2]
      · refine Prod.ext (funext fun i ↦ ?_) rfl
        have := (hlt i).ne'
        simp only [ψ]
        field_simp
        ring
  rwa [e] at h

/-- **Surjectivity.** Where the times are onto on the tangent spaces of a family, every time and
parameter of the box is that of one of its points as soon as the family is not empty. -/
theorem exists_timeParam_eq {I : IntervalGrid k l} {M : Set (Point n l)} (hM : IsBordismFamily I M)
    (hsurj : ∀ p ∈ M, ∀ w : Fin n → ℝ, ∃ v ∈ verticalTangent M p, v.2 = w) (hne : M.Nonempty)
    {q : (Fin n → ℝ) × TopologicalSimplex l} (hq : q ∈ I.box) : ∃ p ∈ M, timeParam p = q := by
  let U := timeParam '' M
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, e⟩ ↦ e ▸ Filter.mem_of_superset
    (hM.image_timeParam_mem_nhds hp (hsurj p hp) univ_mem) (image_mono inter_subset_right)
  have hV : IsOpen (I.box \ U) := isOpen_iff_mem_nhds.2 fun x hx ↦ by
    have : CompactSpace (TopologicalSimplex l) :=
      isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
    obtain ⟨K, hK, hKbox, hKc⟩ := local_compact_nhds (I.isOpen_box.mem_nhds hx.1)
    have hc : IsClosed (timeParam '' (M ∩ timeParam ⁻¹' K)) :=
      ((hM.proper K hKc hKbox).image continuous_timeParam).isClosed
    filter_upwards [hK, hc.isOpen_compl.mem_nhds
      (fun ⟨p, hp, e⟩ ↦ hx.2 ⟨p, hp.1, e⟩ : x ∈ (timeParam '' (M ∩ timeParam ⁻¹' K))ᶜ)]
      with y hyK hy
    exact ⟨hKbox hyK, fun ⟨p, hp, e⟩ ↦ hy ⟨p, ⟨hp, show timeParam p ∈ K from e ▸ hyK⟩, e⟩⟩
  obtain ⟨p, hp⟩ := hne
  by_contra h
  obtain ⟨y, -, hyU, hyV⟩ := (isPreconnected_box I) U (I.box \ U) hU hV
    (fun y hy ↦ (em (y ∈ U)).imp id fun hn ↦ ⟨hy, hn⟩)
    ⟨timeParam p, hM.mem_box p hp, mem_image_of_mem _ hp⟩
    ⟨q, hq, hq, fun ⟨p', hp', e⟩ ↦ h ⟨p', hp', e⟩⟩
  exact hyV.2 hyU

variable {a : SimplexCategory} {σ : StructuredFamily (fieldStructure (frameType n n)) m k a}

/-- The times of the frame at a point. -/
def frameTimes (σ : StructuredFamily (fieldStructure (frameType n n)) m k a)
    (p : σ.family.total) : Fin n → Fin n → ℝ :=
  fun i ↦ (Opens.value σ p i).2

/-- A sheet: independent times at each point, points determined by times and parameters. -/
structure IsSheet (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) : Prop where
  /-- The times of the frame are independent at each point. -/
  linearIndependent : ∀ p, LinearIndependent ℝ (frameTimes σ p)
  /-- The points are determined by their times and parameters. -/
  injOn : InjOn timeParam σ.family.total

namespace IsSheet

variable (h : IsSheet σ)
include h

/-- The times are onto on the tangent spaces of a sheet. -/
theorem exists_mem_verticalTangent {p : Point n a.len} (hp : p ∈ σ.family.total)
    (w : Fin n → ℝ) : ∃ v ∈ verticalTangent σ.family.total p, v.2 = w := by
  have hspan := (h.linearIndependent ⟨p, hp⟩).span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top : w ∈ Submodule.span ℝ (range (frameTimes σ ⟨p, hp⟩)))
  refine ⟨∑ i, c i • Opens.value σ ⟨p, hp⟩ i, Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (((σ.str : TangentField _ σ.family.total).isAdmissible ⟨p, hp⟩).2 i),
    ?_⟩
  rw [← hc, Prod.snd_sum]
  rfl

/-- The times are onto on the tangent spaces of a part of a sheet. -/
theorem exists_mem_verticalTangent_part {β : Fin m} {p : Point n a.len}
    (hp : p ∈ σ.family.part β) (w : Fin n → ℝ) :
    ∃ v ∈ verticalTangent (σ.family.part β) p, v.2 = w := by
  obtain ⟨v, hv, e⟩ := h.exists_mem_verticalTangent (mem_iUnion.2 ⟨β, hp⟩) w
  exact ⟨v, σ.family.verticalTangent_part hp ▸ hv, e⟩

/-- Only one part of a sheet is not empty. -/
theorem part_unique {β γ : Fin m} (hβ : (σ.family.part β).Nonempty)
    (hγ : (σ.family.part γ).Nonempty) : β = γ := by
  obtain ⟨p, hp⟩ := hβ
  obtain ⟨p', hp', e⟩ := exists_timeParam_eq (σ.family.isBordismFamily γ)
    (fun p hp ↦ h.exists_mem_verticalTangent_part hp) hγ
    ((σ.family.isBordismFamily β).mem_box p hp)
  by_contra hne
  refine Set.disjoint_left.1 (σ.family.disjoint hne) hp ?_
  rwa [← h.injOn (mem_iUnion.2 ⟨γ, hp'⟩) (mem_iUnion.2 ⟨β, hp⟩) e]

end IsSheet

open Classical in
/-- The label of the part which is not empty, if there is one. -/
def sheetLabel (σ : StructuredFamily (fieldStructure (frameType n n)) m k a) : Option (Fin m) :=
  if h : ∃ β, (σ.family.part β).Nonempty then some h.choose else none

open Classical in
/-- A point with given time and parameter, if there is one. -/
def overPoint (σ : StructuredFamily (fieldStructure (frameType n n)) m k a)
    (q : (Fin n → ℝ) × TopologicalSimplex a.len) : Option σ.family.total :=
  if h : ∃ p : σ.family.total, timeParam p.1 = q then some h.choose else none

/-- The position over a time and parameter, `x₀` where there is no point. -/
def sheetMap (x₀ : ℕ → ℝ) (σ : StructuredFamily (fieldStructure (frameType n n)) m k a)
    (q : (Fin n → ℝ) × TopologicalSimplex a.len) : ℕ → ℝ :=
  (overPoint σ q).elim x₀ fun p ↦ p.1.1.1

/-- The times of the frame over a time and parameter, `e` where there is no point. -/
def sheetTimes (e : Fin n → Fin n → ℝ)
    (σ : StructuredFamily (fieldStructure (frameType n n)) m k a)
    (q : (Fin n → ℝ) × TopologicalSimplex a.len) : Fin n → Fin n → ℝ :=
  (overPoint σ q).elim e (frameTimes σ)

/-- The values over a time and parameter are those at some point or the default ones. -/
theorem sheetMap_mem {X : Set (ℕ → ℝ)} {x₀ : ℕ → ℝ} (hx₀ : x₀ ∈ X)
    (hX : ∀ p : σ.family.total, p.1.1.1 ∈ X) (q : (Fin n → ℝ) × TopologicalSimplex a.len) :
    sheetMap x₀ σ q ∈ X := by
  unfold sheetMap
  cases overPoint σ q with
  | none => exact hx₀
  | some p => exact hX p

/-- The times over a time and parameter are those at some point or the default ones. -/
theorem sheetTimes_mem {C : Set (Fin n → Fin n → ℝ)} {e : Fin n → Fin n → ℝ} (he : e ∈ C)
    (hC : ∀ p, frameTimes σ p ∈ C) (q : (Fin n → ℝ) × TopologicalSimplex a.len) :
    sheetTimes e σ q ∈ C := by
  unfold sheetTimes
  cases overPoint σ q with
  | none => exact he
  | some p => exact hC p

namespace IsSheet

variable (h : IsSheet σ) {x₀ : ℕ → ℝ} {e : Fin n → Fin n → ℝ}
include h

/-- The label of a sheet is that of its part which is not empty. -/
theorem sheetLabel_eq_some_iff {β : Fin m} :
    sheetLabel σ = some β ↔ (σ.family.part β).Nonempty := by
  unfold sheetLabel
  split_ifs with hex
  · exact ⟨fun e ↦ Option.some_injective _ e ▸ hex.choose_spec,
      fun hβ ↦ congrArg some (h.part_unique hex.choose_spec hβ)⟩
  · exact ⟨fun e ↦ by simp at e, fun hβ ↦ absurd ⟨β, hβ⟩ hex⟩

/-- The point over the time and parameter of a point is that point. -/
theorem overPoint_timeParam (p : σ.family.total) : overPoint σ (timeParam p.1) = some p := by
  have hex : ∃ r : σ.family.total, timeParam r.1 = timeParam p.1 := ⟨p, rfl⟩
  rw [overPoint, dif_pos hex]
  exact congrArg some (Subtype.ext (h.injOn hex.choose.2 p.2 hex.choose_spec))

/-- The position over the time and parameter of a point is its position. -/
theorem sheetMap_timeParam (p : σ.family.total) : sheetMap x₀ σ (timeParam p.1) = p.1.1.1 := by
  simp [sheetMap, h.overPoint_timeParam p]

/-- The times over the time and parameter of a point are those of its frame. -/
theorem sheetTimes_timeParam (p : σ.family.total) :
    sheetTimes e σ (timeParam p.1) = frameTimes σ p := by
  simp [sheetTimes, h.overPoint_timeParam p]

/-- With a label each time and parameter of the box is that of a point. -/
theorem exists_overPoint (hl : (sheetLabel σ).isSome)
    {q : (Fin n → ℝ) × TopologicalSimplex a.len} (hq : q ∈ σ.family.intervals.box) :
    ∃ p : σ.family.total, timeParam p.1 = q := by
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨p, hp, e⟩ := exists_timeParam_eq (σ.family.isBordismFamily β)
    (fun p hp ↦ h.exists_mem_verticalTangent_part hp) (h.sheetLabel_eq_some_iff.1 hβ) hq
  exact ⟨⟨p, mem_iUnion.2 ⟨β, hp⟩⟩, e⟩

/-- The points of a sheet with a label are its graph. -/
theorem total_eq (hl : (sheetLabel σ).isSome) :
    σ.family.total = graphSet σ.family.intervals (sheetMap x₀ σ) := by
  refine Set.ext fun p ↦ ⟨fun hp ↦ ?_, fun ⟨hbox, hG⟩ ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
    exact ⟨(σ.family.isBordismFamily β).mem_box p hβ, (h.sheetMap_timeParam ⟨p, hp⟩).symm⟩
  · obtain ⟨r, hr⟩ := h.exists_overPoint hl hbox
    rw [← hr, h.sheetMap_timeParam] at hG
    obtain ⟨ht, hs⟩ := Prod.ext_iff.1 hr
    rw [show p = r.1 from Prod.ext (Prod.ext hG ht.symm) hs.symm]
    exact r.2

/-- The positions over the box of a sheet form a graph map. -/
theorem isGraphMap (hx₀ : ∃ N, ∀ j, N ≤ j → x₀ j = 0) :
    IsGraphMap σ.family.intervals (sheetMap x₀ σ) := by
  obtain ⟨N₀, hN₀⟩ := hx₀
  obtain ⟨N₁, hchart⟩ := σ.family.isBordismFamily_total.exists_chart_le
  let N := max N₀ N₁
  obtain ⟨hN, hfam⟩ := hchart N (le_max_right _ _)
  have hzero : ∀ q, ∀ j, N ≤ j → sheetMap x₀ σ q j = 0 := fun q j hj ↦ by
    unfold sheetMap
    cases overPoint σ q with
    | none => exact hN₀ j ((le_max_left _ _).trans hj)
    | some p => exact hN p.1 p.2 j hj
  refine ⟨⟨N, fun q _ ↦ hzero q, IsSmoothAlongFibres.of_local fun q hq ↦ ?_⟩, ?_⟩
  · rcases Option.eq_none_or_eq_some (sheetLabel σ) with hl | ⟨β, hl⟩
    · refine ⟨σ.family.intervals.box, σ.family.intervals.isOpen_box, hq, ?_⟩
      have hno : ∀ q, sheetMap x₀ σ q = x₀ := fun q ↦ by
        have : ¬∃ p : σ.family.total, timeParam p.1 = q := fun ⟨⟨p, hp⟩, _⟩ ↦ by
          obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
          simp [h.sheetLabel_eq_some_iff.2 ⟨p, hγ⟩] at hl
        rw [sheetMap, overPoint, dif_neg this]
        rfl
      simp only [hno]
      exact IsSmoothAlongFibres.of_contDiff (g := fun _ : Fin n → ℝ ↦ fun j : Fin N ↦ x₀ j)
        contDiff_const
    obtain ⟨⟨p, hp⟩, rfl⟩ := h.exists_overPoint (by simp [hl]) hq
    let τ := ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ)
    obtain ⟨x, rfl⟩ := exists_inclPoint (hN p hp)
    have hτ : ∀ w : Fin n → ℝ, ∃ v ∈ Submodule.span ℝ
        (tangentConeAt ℝ {y | (y, x.2) ∈ inclPoint N ⁻¹' σ.family.total} x.1), τ v = w := fun w ↦ by
      obtain ⟨v, hv, hvw⟩ := h.exists_mem_verticalTangent hp w
      rw [verticalTangent_inclPoint hN] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact ⟨u, hu, hvw⟩
    obtain ⟨T, π, O, W, g, hT, -, hπτ, hO, -, hxW, hg, hval, huniq⟩ :=
      hfam.exists_graph_preserving_map hp τ hτ
    have hs : Function.Surjective (τ.toLinearMap ∘ₗ T.subtype) := fun w ↦
      ⟨π (0, w), hπτ (0, w)⟩
    obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective _
      (LinearMap.range_eq_top.2 hs)
    let r' : (Fin n → ℝ) →L[ℝ] T := LinearMap.toContinuousLinearMap r
    have hτr : ∀ w, τ (r' w : (Fin N → ℝ) × (Fin n → ℝ)) = w := fun w ↦
      LinearMap.congr_fun hr w
    have hinj : Function.Injective (τ.toLinearMap ∘ₗ T.subtype) := by
      have : FiniteDimensional ℝ T := inferInstance
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := τ.toLinearMap ∘ₗ T.subtype) (by simp [hT])).2 hs
    refine ⟨{q | (r' q.1, q.2) ∈ O}, hO.preimage ((r'.continuous.comp continuous_fst).prodMk
      continuous_snd), ?_, ?_⟩
    · have e : r' x.1.2 = π x.1 := hinj <| by
        change τ (r' x.1.2 : (Fin N → ℝ) × (Fin n → ℝ)) = τ (π x.1 : (Fin N → ℝ) × (Fin n → ℝ))
        rw [hτr, hπτ]
        rfl
      change (r' x.1.2, x.2) ∈ O
      rw [e]
      exact (huniq x hxW hp).1
    refine (((hg.comp_right hO r').comp_left
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).congr (hO.preimage
        ((r'.continuous.comp continuous_fst).prodMk continuous_snd)) fun q hq ↦ ?_)
    obtain ⟨hmem, hπg⟩ := hval _ hq
    have ht : (g (r' q.1, q.2)).2 = q.1 := by
      rw [show (g (r' q.1, q.2)).2 = τ (g (r' q.1, q.2)) from rfl, ← hπτ, hπg, hτr]
    have := h.sheetMap_timeParam (x₀ := x₀) ⟨_, hmem⟩
    rw [show timeParam (inclPoint N (g (r' q.1, q.2), q.2)) = q from Prod.ext ht rfl] at this
    funext j
    simp [this, inclPoint]
  · refine ((σ.family.isBordismFamily_total.bounded).union
      (Bornology.isBounded_singleton (x := x₀))).subset ?_
    rintro _ ⟨q, -, rfl⟩
    unfold sheetMap
    cases overPoint σ q with
    | none => exact Or.inr rfl
    | some p => exact Or.inl ⟨p.1, p.2, rfl⟩

/-- The times over the box of a sheet are continuous. -/
theorem continuousOn_sheetTimes (hx₀ : ∃ N, ∀ j, N ≤ j → x₀ j = 0) :
    ContinuousOn (sheetTimes e σ) σ.family.intervals.box := by
  rcases Option.eq_none_or_eq_some (sheetLabel σ) with hl | ⟨β, hl⟩
  · refine (continuousOn_const (c := e)).congr fun q _ ↦ ?_
    have : ¬∃ p : σ.family.total, timeParam p.1 = q := fun ⟨⟨p, hp⟩, _⟩ ↦ by
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
      simp [h.sheetLabel_eq_some_iff.2 ⟨p, hγ⟩] at hl
    rw [sheetTimes, overPoint, dif_neg this]
    rfl
  have hG := (h.isGraphMap hx₀).continuousOn
  have hmem : ∀ q : σ.family.intervals.box,
      (((sheetMap x₀ σ q, q.1.1), q.1.2) : Point n a.len) ∈ σ.family.total := fun q ↦ by
    rw [h.total_eq (x₀ := x₀) (by simp [hl])]
    exact ⟨q.2, rfl⟩
  have hc : Continuous fun q : σ.family.intervals.box ↦ frameTimes σ ⟨_, hmem q⟩ :=
    (continuous_pi fun i ↦ continuous_snd.comp ((continuous_apply i).comp
      (σ.str : TangentField _ σ.family.total).continuous_value)).comp
      ((((continuousOn_iff_continuous_domRestrict.1 hG).prodMk
        (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk hmem)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hc.congr fun q ↦ (h.sheetTimes_timeParam ⟨_, hmem q⟩).symm

/-- The graph data of a sheet. -/
def data (hx₀ : ∃ N, ∀ j, N ≤ j → x₀ j = 0) (he : LinearIndependent ℝ e) : GraphData n m k a where
  grid := σ.family.intervals
  label := sheetLabel σ
  map := sheetMap x₀ σ
  times := sheetTimes e σ
  isGraphMap := h.isGraphMap hx₀
  continuousOn_times := h.continuousOn_sheetTimes hx₀
  linearIndependent q _ := sheetTimes_mem (C := {A | LinearIndependent ℝ A}) he
    h.linearIndependent q

/-- **A sheet is the bordism of its graph data.** -/
theorem bordism_data (hx₀ : ∃ N, ∀ j, N ≤ j → x₀ j = 0) (he : LinearIndependent ℝ e) :
    (h.data hx₀ he).bordism = σ := by
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun i ↦ ?_
  · change sheetLabel σ = some β ∧ p ∈ graphSet σ.family.intervals (sheetMap x₀ σ) ↔ _
    constructor
    · rintro ⟨hl, hp⟩
      rw [← h.total_eq (by simp [hl])] at hp
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 hp
      rwa [h.part_unique (h.sheetLabel_eq_some_iff.1 hl) ⟨p, hγ⟩]
    · intro hp
      have hl := h.sheetLabel_eq_some_iff.2 ⟨p, hp⟩
      refine ⟨hl, ?_⟩
      rw [← h.total_eq (by simp [hl])]
      exact mem_iUnion.2 ⟨β, hp⟩
  · obtain ⟨hl, hpg⟩ := (h.data hx₀ he).mem_total_iff.1 hp
    have hv := ((σ.str : TangentField _ σ.family.total).isAdmissible ⟨p, hp'⟩).2 i
    rw [congrArg (fun T ↦ verticalTangent T p) (h.total_eq (x₀ := x₀) hl),
      (h.isGraphMap hx₀).mem_verticalTangent_iff hpg] at hv
    refine Eq.trans ?_ hv.symm
    change graphVelocity (sheetMap x₀ σ) (timeParam p) (sheetTimes e σ (timeParam p) i) = _
    rw [h.sheetTimes_timeParam ⟨p, hp'⟩]
    rfl

variable {b : SimplexCategory} (f : b ⟶ a)

end IsSheet

namespace GraphData

variable (D : GraphData n m k a)

/-- The bordism of graph data is a sheet. -/
theorem isSheet : IsSheet D.bordism :=
  ⟨fun p ↦ D.linearIndependent _ (D.mem_total_iff.1 p.2).2.1, D.injOn_timeParam⟩

/-- The box of a grid is not empty. -/
theorem nonempty_box : D.grid.box.Nonempty := by
  obtain ⟨s⟩ : Nonempty (TopologicalSimplex a.len) := inferInstance
  refine ⟨(fun i ↦ ((D.grid i).lo 0 s + (D.grid i).hi (Fin.last _) s) / 2, s), fun i ↦ ?_⟩
  have := ((D.grid i).lo_lt_hi 0 s).trans_le ((D.grid i).monotone_hi s (Fin.le_last 0))
  constructor <;> simp only <;> linarith

/-- The label of the bordism of graph data is the given one. -/
theorem sheetLabel_bordism : sheetLabel D.bordism = D.label := by
  refine Option.ext fun β ↦ D.isSheet.sheetLabel_eq_some_iff.trans ⟨fun ⟨p, hp⟩ ↦ hp.1, fun hl ↦ ?_⟩
  obtain ⟨q, hq⟩ := D.nonempty_box
  exact ⟨((D.map q, q.1), q.2), hl, hq, rfl⟩

/-- Where there is a label, the values over the box are those of the graph data. -/
theorem sheetValues_bordism (x₀ : ℕ → ℝ) (e : Fin n → Fin n → ℝ) (hl : D.label.isSome)
    {q : (Fin n → ℝ) × TopologicalSimplex a.len} (hq : q ∈ D.grid.box) :
    sheetMap x₀ D.bordism q = D.map q ∧ sheetTimes e D.bordism q = D.times q := by
  have hp : ((D.map q, q.1), q.2) ∈ D.family.total := D.mem_total_iff.2 ⟨hl, hq, rfl⟩
  exact ⟨D.isSheet.sheetMap_timeParam ⟨_, hp⟩, D.isSheet.sheetTimes_timeParam ⟨_, hp⟩⟩

end GraphData

namespace IsSheet

variable (h : IsSheet σ) {b : SimplexCategory} (f : b ⟶ a)
include h

/-- Pulling back keeps the label of a sheet. -/
theorem sheetLabel_reindex :
    sheetLabel (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f) = sheetLabel σ := by
  have he : LinearIndependent ℝ (fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℝ)) :=
    Pi.linearIndependent_single_one (Fin n) ℝ
  conv_lhs => rw [← h.bordism_data (x₀ := 0) ⟨0, fun _ _ ↦ rfl⟩ he]
  rw [GraphData.reindex_bordism, GraphData.sheetLabel_bordism]
  change (sheetLabel σ).bind some = sheetLabel σ
  cases sheetLabel σ <;> rfl

/-- With a label, the values over the box of a pulled back sheet are the pulled back values. -/
theorem sheetValues_reindex {x₀ : ℕ → ℝ} {e : Fin n → Fin n → ℝ}
    (hx₀ : ∃ N, ∀ j, N ≤ j → x₀ j = 0) (he : LinearIndependent ℝ e) (hl : (sheetLabel σ).isSome)
    {q : (Fin n → ℝ) × TopologicalSimplex b.len}
    (hq : q ∈ (σ.family.intervals.reindex (fun _ ↦ OrderHom.id) f).box) :
    sheetMap x₀ (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f) q =
        sheetMap x₀ σ (q.1, TopologicalSimplex.map f q.2) ∧
      sheetTimes e (StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f) q =
        sheetTimes e σ (q.1, TopologicalSimplex.map f q.2) := by
  have hb : StructuredFamily.reindex σ some (fun _ ↦ OrderHom.id) f =
      ((h.data hx₀ he).reindex some (fun _ ↦ OrderHom.id) f).bordism := by
    conv_lhs => rw [← h.bordism_data hx₀ he, GraphData.reindex_bordism]
  rw [hb]
  refine GraphData.sheetValues_bordism _ x₀ e ?_ hq
  change ((sheetLabel σ).bind some).isSome
  cases hs : sheetLabel σ <;> simp_all

end IsSheet

end CobordismProgram.Walls.Planar
