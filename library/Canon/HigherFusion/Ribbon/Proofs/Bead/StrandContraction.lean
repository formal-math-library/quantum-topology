import Canon.HigherFusion.Ribbon.Proofs.Bead.Flattening
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandSlides
import Canon.HigherFusion.Ribbon.Proofs.BeadFamilies
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Contracting the times of strands

An upright family with beads moves to one of vertical lines: at time `r` the point with last time
`t` lies where the strand is at the time `r` of the way from `t` to the middle of the box, with the
colour and height of its own strand at `t` and its path flattened by `r`.  Vertical members stay.

## Main definitions

* `HigherFusion.Bead.IsVerticalMember μ`: all paths constant at the base plane.
* `HigherFusion.Bead.contractMember`: the moved members.

## Main results

* `HigherFusion.Bead.IsStrandSlide.of_isVerticalMember`: vertical members are vertical lines.
* `HigherFusion.Bead.exists_contraction`: the moving family.
-/

open Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside)
open TangleGeneral.Labels (PathSpace regridLabels union_eq_part)
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {c : ℕ} {P : Type} [TopologicalSpace P]
  {K K' : Fin (2 + 1) → ℕ}

/-- All paths of the member are constant at the base plane. -/
def IsVerticalMember (μ : TangMember (beadPlane S) K) : Prop :=
  ∀ e z, μ.label e = some z → z.1.2 = ContinuousMap.const I (basePoint 0 2 1)

/-- New intervals keep a vertical member. -/
theorem IsVerticalMember.regrid {μ : TangMember (beadPlane S) K} (h : IsVerticalMember μ)
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) : IsVerticalMember (regridLabels lo hi μ) :=
  fun e z hz ↦ h e z (of_label_regridLabels hz).2

/-- Vertical members are upright. -/
theorem IsVerticalMember.isUprightMember {μ : TangMember (beadPlane S) K}
    (h : IsVerticalMember μ) : IsUprightMember μ :=
  fun e z hz ↦ isUpright_of_const (h e z hz)

/-- The time `r` of the way from `t` to `m`. -/
def timeTowards (r m t : ℝ) : ℝ :=
  (1 - r) * t + r * m

/-- It stays in the intervals of both. -/
theorem timeTowards_mem_Ioo {a b r m t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hm : m ∈ Ioo a b)
    (ht : t ∈ Ioo a b) : timeTowards r m t ∈ Ioo a b :=
  convex_Ioo (𝕜 := ℝ) a b ht hm (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)

/-- A point with its last time moved towards `m`. -/
def towardsPoint (r m : ℝ) (e : Canon.Bordism.Ambient (2 + 1)) : Canon.Bordism.Ambient (2 + 1) :=
  (e.1, Function.update e.2 2 (timeTowards r m (e.2 2)))

/-- The middle of the box in the last direction. -/
def lastMiddle (μ : TangMember (beadPlane S) K) : ℝ :=
  (μ.base.lo 2 0 + μ.base.hi 2 (Fin.last _)) / 2

variable {v : P → TangMember (beadPlane S) K}

omit [TopologicalSpace P] in
/-- Upright members start upright. -/
theorem startsUpright_of_isUprightMember (h : ∀ s, IsUprightMember (v s)) : StartsUpright v :=
  fun s e z hz ↦ h s e z hz 0

/-- The middle is a last time of the box. -/
theorem lastMiddle_mem (hv : IsTangFamily v) (s : P) : (lastMiddle (v s), s) ∈ lastTimes v := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have h : (v s).base.lo 2 0 < (v s).base.hi 2 (Fin.last _) := by
    rw [← congrFun hG s]
    exact (G.grid.lo_lt_hi 2 0 s).trans_le (G.grid.monotone_hi 2 s (Fin.zero_le _))
  constructor <;> simp only [lastMiddle] <;> linarith

variable {T : Canon.Bordism.Ambient (2 + 1) × P → ℝ → Canon.Bordism.Ambient (2 + 1)}

/-- **A vertical member consists of vertical lines.** -/
theorem IsStrandSlide.of_isVerticalMember (hT : IsStrandSlide v T) (hv : IsTangFamily v)
    (hup : StartsUpright v) {p : Canon.Bordism.Ambient (2 + 1) × P}
    (hp : p ∈ totalSet fun s ↦ (v s).base) (hvert : IsVerticalMember (v p.2)) {t : ℝ}
    (ht : (t, p.2) ∈ lastTimes v) : T p t = (p.1.1, Function.update p.1.2 2 t) := by
  set J : Set ℝ := Ioo ((v p.2).base.lo 2 0) ((v p.2).base.hi 2 (Fin.last _))
  have hd : ∀ i : Fin (2 + 1), i ≠ 2 → ∀ t₀ ∈ J, HasDerivAt (fun t ↦ (T p t).2 i) 0 t₀ := by
    intro i hi t₀ ht₀
    obtain ⟨hmem, hlast⟩ := hT.mem p hp t₀ ht₀
    obtain ⟨O, W, ρ, h, hW, hn⟩ := exists_isLastGraph hv hup hmem
    obtain ⟨w, -, hwv⟩ := hv.exists_label
    have hlab := (hwv ⟨_, hmem⟩).1
    have hn' := hn _ hlab
    rw [hvert _ _ hlab] at hn'
    obtain ⟨a, ha⟩ := exists_smul_eq_of_plane_apply_eq_zero (basePoint 0 2 1)
      basePoint_apply_verticalVector verticalVector_ne_zero hn'
    have hD : (graphVelocity ρ (t₀, p.2)).2 i = 0 := by
      have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (2 + 1)) ↦ x (.inr i)) ha
      simp only [hlast, toEuclid_apply_inr] at h'
      rw [← h']
      simp [verticalVector, hi]
    have hO : (t₀, p.2) ∈ O := by
      have := (h.unique _ hW hmem).1
      rwa [hlast] at this
    let pri : Canon.Bordism.Ambient (2 + 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 + 1) ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (2 + 1) → ℝ))
    have hρ : HasDerivAt (fun t ↦ pri (inclLinear (2 + 1) 0 (ρ (t, p.2)))) 0 t₀ := by
      have hd := ((pri.comp (inclLinear (2 + 1) 0)).hasFDerivAt.comp t₀
        (h.smooth.hasFDerivAt hO)).hasDerivAt
      exact hd.congr_deriv hD
    refine hρ.congr_of_eventuallyEq ?_
    have hc : ContinuousWithinAt (fun t ↦ ((T p t, p.2) : Canon.Bordism.Ambient (2 + 1) × P))
        J t₀ :=
      ((hT.continuousOn (p, t₀) ⟨hp, ht₀⟩).comp (f := fun t ↦ (p, t)) (by fun_prop)
        fun t ht ↦ ⟨hp, ht⟩).prodMk continuousWithinAt_const
    filter_upwards [(nhdsWithin_eq_nhds.2 (isOpen_Ioo.mem_nhds ht₀)) ▸
      hc.preimage_mem_nhdsWithin (h.isOpen_nhd.mem_nhds hW), isOpen_Ioo.mem_nhds ht₀] with t htW htJ
    obtain ⟨hm, hl⟩ := hT.mem p hp t htJ
    have he := (h.unique _ htW hm).2
    rw [hl] at he
    exact (congrArg pri he).symm
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · rw [hv.fst_eq_zero p.2 _ (hT.mem p hp t ht).1, hv.fst_eq_zero p.2 _ hp]
  · by_cases hi : i = 2
    · subst hi
      change (T p t).2 2 = Function.update p.1.2 2 t 2
      rw [Function.update_self]
      exact (hT.mem p hp t ht).2
    · change (T p t).2 i = Function.update p.1.2 2 t i
      rw [Function.update_of_ne hi]
      have hc := IsOpen.is_const_of_deriv_eq_zero (f := fun t ↦ (T p t).2 i) (s := J) isOpen_Ioo
        isPreconnected_Ioo (fun x hx ↦ (hd i hi x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (hd i hi x hx).deriv) ht (mem_lastTimes hv hp)
      rw [hT.self p hp] at hc
      exact hc

/-- A colour and a height with the path of a label. -/
def withColourHeight (x : S × ℝ) (z : PathSpace (beadPlane S)) : PathSpace (beadPlane S) :=
  ⟨(x, z.1.2), z.2⟩

/-- The points of a moved member. -/
def contractSet (v : P → TangMember (beadPlane S) K) (a : I × P) :
    Set (Canon.Bordism.Ambient (2 + 1)) :=
  {e | e ∈ timesInside (v a.2).base.lo (v a.2).base.hi ∧
    towardsPoint a.1 (lastMiddle (v a.2)) e ∈ (v a.2).base.union}

open Classical in
/-- **The moved member**, at a time and a parameter. -/
def contractMember (v : P → TangMember (beadPlane S) K)
    (T : Canon.Bordism.Ambient (2 + 1) × P → ℝ → Canon.Bordism.Ambient (2 + 1)) (a : I × P) :
    TangMember (beadPlane S) K :=
  ⟨⟨(v a.2).base.lo, (v a.2).base.hi, fun _ ↦ contractSet v a⟩, fun e ↦
    if e ∈ contractSet v a then
      ((v a.2).label (towardsPoint a.1 (lastMiddle (v a.2)) e)).bind fun z ↦
        if h : IsUpright z then
          ((v a.2).label (T (towardsPoint a.1 (lastMiddle (v a.2)) e, a.2) (e.2 2))).map fun z' ↦
            withColourHeight z'.1.1 (flattenLabel a.1 z h)
        else none
    else none⟩

omit [TopologicalSpace P] in
/-- The points of a moved member. -/
theorem union_contractMember (a : I × P) :
    (contractMember v T a).base.union = contractSet v a :=
  union_eq_part _

omit [TopologicalSpace P] in
/-- The last time of a moved point is one of the box. -/
theorem last_mem_of_mem_contractSet {a : I × P} {e : Canon.Bordism.Ambient (2 + 1)}
    (he : e ∈ contractSet v a) : (e.2 2, a.2) ∈ lastTimes v :=
  he.1 2

/-- Sliding back a moved point gives the point of its strand at its own time. -/
theorem slide_mem_of_mem_contractSet (hT : IsStrandSlide v T) {a : I × P}
    {e : Canon.Bordism.Ambient (2 + 1)} (he : e ∈ contractSet v a) :
    (T (towardsPoint a.1 (lastMiddle (v a.2)) e, a.2) (e.2 2), a.2) ∈
        totalSet (fun s ↦ (v s).base) ∧
      (T (towardsPoint a.1 (lastMiddle (v a.2)) e, a.2) (e.2 2)).2 2 = e.2 2 :=
  hT.mem _ he.2 _ (last_mem_of_mem_contractSet he)

variable (hv : IsTangFamily v) (hu : ∀ s, IsUprightMember (v s)) (hT : IsStrandSlide v T)

include hv hu hT

/-- The labels of a moved member. -/
theorem label_contractMember {a : I × P} {e : Canon.Bordism.Ambient (2 + 1)}
    {z : PathSpace (beadPlane S)} (h : (contractMember v T a).label e = some z) :
    e ∈ contractSet v a ∧ ∃ z₀ z₁,
      (v a.2).label (towardsPoint a.1 (lastMiddle (v a.2)) e) = some z₀ ∧
      (v a.2).label (T (towardsPoint a.1 (lastMiddle (v a.2)) e, a.2) (e.2 2)) = some z₁ ∧
      ∃ h₀ : IsUpright z₀, z = withColourHeight z₁.1.1 (flattenLabel a.1 z₀ h₀) := by
  obtain ⟨w, -, hwv⟩ := hv.exists_label
  simp only [contractMember] at h
  split_ifs at h with he
  have h₀ : (v a.2).label (towardsPoint a.1 (lastMiddle (v a.2)) e) =
      some (w ⟨(_, a.2), he.2⟩) := (hwv ⟨(_, a.2), he.2⟩).1
  have h₁ : (v a.2).label (T (towardsPoint a.1 (lastMiddle (v a.2)) e, a.2) (e.2 2)) =
      some (w ⟨_, (slide_mem_of_mem_contractSet hT he).1⟩) :=
    (hwv ⟨_, (slide_mem_of_mem_contractSet hT he).1⟩).1
  rw [h₀, Option.bind_some, dif_pos (hu _ _ _ h₀), h₁, Option.map_some] at h
  exact ⟨he, _, _, h₀, h₁, hu _ _ _ h₀, (Option.some_injective _ h).symm⟩

/-- Moved members are upright. -/
theorem isUprightMember_contractMember (a : I × P) :
    IsUprightMember (contractMember v T a) := fun e z hz ↦ by
  obtain ⟨-, z₀, z₁, -, -, h₀, rfl⟩ := label_contractMember hv hu hT hz
  exact isUpright_flattenLabel _ z₀ h₀

/-- Moved members have the colours and heights of the member. -/
theorem exists_label_of_contractMember {a : I × P} {e : Canon.Bordism.Ambient (2 + 1)}
    {z : PathSpace (beadPlane S)} (h : (contractMember v T a).label e = some z) :
    ∃ e' z', (v a.2).label e' = some z' ∧ z'.1.1 = z.1.1 := by
  obtain ⟨-, z₀, z₁, -, h₁, h₀, rfl⟩ := label_contractMember hv hu hT h
  exact ⟨_, z₁, h₁, rfl⟩

/-- The moved members form a family of tangles. -/
theorem isTangFamily_contractMember : IsTangFamily (contractMember v T) := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hM := isParamFamilyIn_part G hG hv
  have hlo : ∀ s i j, (v s).base.lo i j = G.grid.lo i j s := fun s i j ↦ by
    rw [← congrFun hG s]
    rfl
  have hhi : ∀ s i j, (v s).base.hi i j = G.grid.hi i j s := fun s i j ↦ by
    rw [← congrFun hG s]
    rfl
  have hm : Continuous fun s ↦ lastMiddle (v s) := by
    simp only [lastMiddle, hlo, hhi]
    fun_prop
  have hpart : ∀ (e : Canon.Bordism.Ambient (2 + 1)) (s : P),
      (e, s) ∈ G.part 0 ↔ e ∈ (v s).base.union := fun e s ↦
    Set.ext_iff.1 (fibre_part_eq_union G hG s) e
  let Ψ : Canon.Bordism.Ambient (2 + 1) × (I × P) → Canon.Bordism.Ambient (2 + 1) × P :=
    fun q ↦ (towardsPoint q.2.1 (lastMiddle (v q.2.2)) q.1, q.2.2)
  have hΨ : Continuous Ψ := by
    have hm' : Continuous fun q : Canon.Bordism.Ambient (2 + 1) × (I × P) ↦
        lastMiddle (v q.2.2) := hm.comp (by fun_prop)
    simp only [Ψ, towardsPoint, timeTowards]
    fun_prop
  have hmem : ∀ q : Canon.Bordism.Ambient (2 + 1) × (I × P),
      q ∈ totalSet (fun a ↦ (contractMember v T a).base) ↔ q.1 ∈ contractSet v q.2 := fun q ↦ by
    change q.1 ∈ (contractMember v T q.2).base.union ↔ _
    rw [union_contractMember]
  have hup := startsUpright_of_isUprightMember hu
  refine isTangFamily_of_lastGraphs (G.grid.pull ⟨fun a : I × P ↦ a.2, continuous_snd⟩)
    (fun a ↦ hlo a.2) (fun a ↦ hhi a.2)
    (fun q hq ↦ (hv.fst_eq_zero q.2.2 (Ψ q).1 ((hmem q).1 hq).2 : (Ψ q).1.1 = 0))
    (fun q hq ↦ ((hmem q).1 hq).1) (fun q hq hbox ↦ (hmem q).2 ⟨hbox, ?_⟩)
    (fun q hq i hi j ↦ ?_) (fun a e he ↦ ?_) (fun q hq ↦ ?_) ?_
  · refine (hpart _ _).1 (hM.isClosed (Ψ q) (map_mem_closure hΨ hq fun x hx ↦
      (hpart _ _).2 ((hmem x).1 hx).2) fun i ↦ ?_)
    have hb : ∀ i, q.1.2 i ∈ Ioo (G.grid.lo i 0 q.2.2) (G.grid.hi i (Fin.last _) q.2.2) :=
      fun i ↦ by
        rw [← hlo, ← hhi]
        exact hbox i
    by_cases hi : i = 2
    · subst hi
      simp only [Ψ, paramTime, towardsPoint, Function.update_self]
      refine timeTowards_mem_Ioo q.2.1.2 ?_ (hb 2)
      rw [← hlo, ← hhi]
      exact lastMiddle_mem hv q.2.2
    · simp only [Ψ, paramTime, towardsPoint, Function.update_of_ne hi]
      exact hb i
  · have h := notMem_Icc_of_ne_last hv hup (p := Ψ q) ((hmem q).1 hq).2 hi j
    simp only [Ψ, towardsPoint, Function.update_of_ne hi] at h
    exact h
  · rw [union_contractMember] at he
    simp only [contractMember, if_neg he]
  · obtain ⟨hqbox, hq'⟩ := (hmem q).1 hq
    obtain ⟨O, W, ρ, h, hW, hn⟩ := exists_isLastGraph hv hup (p := Ψ q) hq'
    let g : ℝ × (I × P) → ℝ := fun x ↦ timeTowards x.2.1 (lastMiddle (v x.2.2)) x.1
    have hg : Continuous g := by
      have hm' : Continuous fun x : ℝ × (I × P) ↦ lastMiddle (v x.2.2) := hm.comp (by fun_prop)
      simp only [g, timeTowards]
      fun_prop
    let O' : Set (ℝ × (I × P)) := {x | (g x, x.2.2) ∈ O ∧ (x.1, x.2.2) ∈ lastTimes v}
    let ρ' : ℝ × (I × P) → GraphSpace := fun x ↦ ρ (g x, x.2.2) + (x.1 - g x) • lastAxis
    let W' : Set (Canon.Bordism.Ambient (2 + 1) × (I × P)) :=
      Ψ ⁻¹' W ∩ {x | (x.1.2 2, x.2.2) ∈ lastTimes v}
    have hO' : IsOpen O' := (h.isOpen_dom.preimage (by fun_prop)).inter
      ((isOpen_lastTimes hv).preimage (by fun_prop))
    have hW' : IsOpen W' := (h.isOpen_nhd.preimage hΨ).inter
      ((isOpen_lastTimes hv).preimage (by fun_prop))
    have hgs : IsSmoothAlongFibres g O' := by
      refine (isSmoothAlongFibres_iff_forall.2 fun k ↦ ?_ : IsSmoothAlongFibres g univ).mono
        (subset_univ _)
      rcases k with _ | k
      · exact (IsContDiffAlongFibres.zero_iff isOpen_univ).2 hg.continuousOn
      · have hd : ∀ x : ℝ × (I × P), HasFDerivAt (fun t ↦ g (t, x.2))
            ((1 - (x.2.1 : ℝ)) • ContinuousLinearMap.id ℝ ℝ) x.1 := fun x ↦ by
          have := (((1 - (x.2.1 : ℝ)) • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
            (x := x.1)).add_const ((x.2.1 : ℝ) * lastMiddle (v x.2.2))
          exact this
        refine (IsContDiffAlongFibres.succ_iff isOpen_univ).2 ⟨hg.continuousOn,
          fun x _ ↦ (hd x).differentiableAt, ?_⟩
        refine ((isSmoothAlongFibres_of_snd (f := fun a : I × P ↦
          (1 - (a.1 : ℝ)) • ContinuousLinearMap.id ℝ ℝ) (U := univ)
            (Continuous.continuousOn (by fun_prop))).contDiffAlongFibres k).congr isOpen_univ ?_
        exact fun x _ ↦ (hd x).fderiv
    have hρ' : IsSmoothAlongFibres ρ' O' := by
      refine IsSmoothAlongFibres.add ?_ (IsSmoothAlongFibres.comp_left
        (f := fun x : ℝ × (I × P) ↦ x.1 - g x) ?_ ((ContinuousLinearMap.id ℝ ℝ).smulRight lastAxis))
      · exact (h.smooth.pullback (g := fun a : I × P ↦ a.2) continuous_snd).comp hgs hO'
          (h.isOpen_dom.preimage (by fun_prop)) fun x hx ↦ hx.1
      · refine ((IsSmoothAlongFibres.of_contDiff (g := fun t : ℝ ↦ t) contDiff_id).add
          (hgs.comp_left (-ContinuousLinearMap.id ℝ ℝ))).congr hO' fun x _ ↦ ?_
        simp [sub_eq_add_neg]
    have hincl : ∀ x : ℝ × (I × P), inclLinear (2 + 1) 0 (ρ' x) =
        inclLinear (2 + 1) 0 (ρ (g x, x.2.2)) + (x.1 - g x) • inclLinear (2 + 1) 0 lastAxis :=
      fun x ↦ by simp only [ρ', map_add, map_smul]
    have haxis : inclLinear (2 + 1) 0 lastAxis = ((0, Pi.single 2 1) : Canon.Bordism.Ambient 3) :=
      Prod.ext (funext fun j ↦ by simp [lastAxis, inclLinear]) rfl
    refine ⟨O', W', ρ', ⟨hO', hW', hρ', fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx hxM ↦ ?_⟩,
      ⟨hW, hqbox 2⟩, fun z hz ↦ ?_⟩
    · refine (hmem _).2 ⟨fun i ↦ ?_, ?_⟩
      · rw [hincl, haxis]
        have hb := (hM.mem_box _ ((hpart _ _).2 (h.mem _ hx.1))) i
        simp only [paramTime] at hb
        rw [← hlo, ← hhi] at hb
        by_cases hi : i = 2
        · subst hi
          have hl := h.last _ hx.1
          simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one]
          rw [show (inclLinear (2 + 1) 0 (ρ (g x, x.2.2))).2 2 = g x from hl, add_sub_cancel]
          exact hx.2
        · simpa [Pi.single_eq_of_ne hi] using hb
      · have : towardsPoint x.2.1 (lastMiddle (v x.2.2)) (inclLinear (2 + 1) 0 (ρ' x)) =
            inclLinear (2 + 1) 0 (ρ (g x, x.2.2)) := by
          have hl : (inclLinear (2 + 1) 0 (ρ (g x, x.2.2))).2 2 = g x := h.last _ hx.1
          rw [hincl, haxis]
          refine Prod.ext (by simp [towardsPoint]) (funext fun i ↦ ?_)
          by_cases hi : i = 2
          · subst hi
            simp only [towardsPoint, Function.update_self, Prod.snd_add, Prod.smul_snd,
              Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
            rw [hl, add_sub_cancel]
          · simp [towardsPoint, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
        rw [this]
        exact h.mem _ hx.1
    · change lastTime (ρ (g x, x.2.2) + _) = _
      rw [map_add, map_smul, h.last _ hx.1, lastTime_lastAxis, smul_eq_mul, mul_one,
        add_sub_cancel]
    · obtain ⟨hxb, hxu⟩ := (hmem x).1 hxM
      obtain ⟨hO₁, he₁⟩ := h.unique (Ψ x) hx.1 hxu
      simp only [Ψ, towardsPoint, Function.update_self] at hO₁ he₁
      refine ⟨⟨hO₁, hx.2⟩, ?_⟩
      rw [hincl, haxis]
      change inclLinear (2 + 1) 0 (ρ (timeTowards _ _ _, x.2.2)) + _ = _
      rw [he₁]
      refine Prod.ext (by simp) (funext fun i ↦ ?_)
      by_cases hi : i = 2
      · subst hi
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Function.update_self, smul_eq_mul, mul_one]
        exact add_sub_cancel _ _
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    · obtain ⟨he, z₀, z₁, hz₀, -, h₀, rfl⟩ := label_contractMember hv hu hT hz
      have hn₀ := hn z₀ hz₀
      have hg' : g (q.1.2 2, q.2) = (towardsPoint q.2.1 (lastMiddle (v q.2.2)) q.1).2 2 := by
        simp [g, towardsPoint]
      have hxO : (g (q.1.2 2, q.2), q.2.2) ∈ O := by
        rw [hg']
        exact (h.unique _ hW hq').1
      set D := graphVelocity ρ ((towardsPoint q.2.1 (lastMiddle (v q.2.2)) q.1).2 2, q.2.2)
      have hD : graphVelocity ρ' (q.1.2 2, q.2) =
          (1 - (q.2.1 : ℝ)) • D + (q.2.1 : ℝ) • inclLinear (2 + 1) 0 lastAxis := by
        have hd₁ : HasDerivAt (fun t ↦ g (t, q.2)) (1 - (q.2.1 : ℝ)) (q.1.2 2) := by
          simpa [g, timeTowards] using ((hasDerivAt_id (q.1.2 2)).const_mul
            (1 - (q.2.1 : ℝ))).add_const ((q.2.1 : ℝ) * lastMiddle (v q.2.2))
        have hd₂ := ((h.smooth.hasFDerivAt hxO).hasDerivAt.scomp (q.1.2 2) hd₁).add
          (((hasDerivAt_id (q.1.2 2)).sub hd₁).smul_const lastAxis)
        have he₂ : fibreDeriv ρ' (q.1.2 2, q.2) 1 =
            (1 - (q.2.1 : ℝ)) • fibreDeriv ρ (g (q.1.2 2, q.2), q.2.2) 1 +
              (1 - (1 - (q.2.1 : ℝ))) • lastAxis :=
          DFunLike.congr_fun hd₂.hasFDerivAt.fderiv 1 |>.trans (by simp)
        simp only [graphVelocity, D, he₂, map_add, map_smul, sub_sub_cancel, hg']
      change (TangleGeneral.pushPlane (flatScale q.2.1) (z₀.1.2 0)
        fun v ↦ flatScale_injective (h₀ 0) q.2.1 v).1
        (toEuclid (2 + 1) (graphVelocity ρ' (q.1.2 2, q.2))) = 0
      rw [show toEuclid (2 + 1) (graphVelocity ρ' (q.1.2 2, q.2)) =
        flatScale q.2.1 (toEuclid (2 + 1) D) from ?_]
      · exact pushPlane_apply_map _ _ hn₀
      · have hax : toEuclid (2 + 1) (inclLinear (2 + 1) 0 lastAxis) = verticalVector := by
          rw [haxis]
          ext (i | i)
          · exact i.elim0
          · change (Pi.single 2 (1 : ℝ) : Fin (2 + 1) → ℝ) i = verticalVector (.inr i)
            simp [verticalVector, Pi.single_apply]
        have hDz : inner ℝ verticalVector (toEuclid (2 + 1) D) = 1 := by
          rw [real_inner_comm, inner_verticalVector, toEuclid_apply_inr]
          exact h.graphVelocity_last ((h.unique _ hW hq').1)
        rw [hD, map_add, map_smul, map_smul, hax, flatScale_apply, hDz, one_smul]
  · let i₀ : totalSet (fun a ↦ (contractMember v T a).base) → totalSet fun s ↦ (v s).base :=
      fun p ↦ ⟨Ψ p.1, ((hmem p.1).1 p.2).2⟩
    have hi₀ : Continuous i₀ := (hΨ.comp continuous_subtype_val).subtype_mk _
    let i₁ : totalSet (fun a ↦ (contractMember v T a).base) → totalSet fun s ↦ (v s).base :=
      fun p ↦ ⟨(T (Ψ p.1) (p.1.1.2 2), p.1.2.2),
        (slide_mem_of_mem_contractSet hT ((hmem p.1).1 p.2)).1⟩
    let f₁ : totalSet (fun a ↦ (contractMember v T a).base) →
        (Canon.Bordism.Ambient (2 + 1) × P) × ℝ := fun p ↦ (Ψ p.1, p.1.1.2 2)
    have hf₁ : Continuous f₁ := (hΨ.comp continuous_subtype_val).prodMk
      ((continuous_apply 2).comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
    have hT₁ : Continuous fun p ↦ T (f₁ p).1 (f₁ p).2 :=
      hT.continuousOn.comp_continuous hf₁ fun p ↦
        ⟨((hmem p.1).1 p.2).2, ((hmem p.1).1 p.2).1 2⟩
    have hi₁ : Continuous i₁ :=
      (hT₁.prodMk (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
    have hz₀ : ∀ p, IsUpright (w (i₀ p)) := fun p ↦ hu _ _ _ (hwv (i₀ p)).1
    let w' : totalSet (fun a ↦ (contractMember v T a).base) → PathSpace (beadPlane S) := fun p ↦
      withColourHeight (w (i₁ p)).1.1 (flattenLabel (p.1.2.1 : ℝ) (w (i₀ p)) (hz₀ p))
    have hr : Continuous fun p : totalSet (fun a ↦ (contractMember v T a).base) ↦ (p.1.2.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    have hflat := continuous_flattenLabel hr (hw.comp hi₀) hz₀
    have hw' : Continuous w' :=
      ((continuous_fst.comp (continuous_subtype_val.comp (hw.comp hi₁))).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp hflat))).subtype_mk _
    refine ⟨w', hw', fun p ↦ ?_⟩
    have hp := (hmem p.1).1 p.2
    simp only [contractMember, if_pos hp]
    rw [show (v p.1.2.2).label (towardsPoint p.1.2.1 (lastMiddle (v p.1.2.2)) p.1.1) = _ from
      (hwv (i₀ p)).1, Option.bind_some, dif_pos (hz₀ p)]
    rw [show (v p.1.2.2).label (T (towardsPoint p.1.2.1 (lastMiddle (v p.1.2.2)) p.1.1, p.1.2.2)
      (p.1.1.2 2)) = _ from (hwv (i₁ p)).1, Option.map_some]

/-- The moved members form a family with beads when the members do. -/
theorem isBeadFamily_contractMember (h : IsBeadFamily c v) :
    IsBeadFamily c (contractMember v T) := by
  have hv' := isTangFamily_contractMember hv hu hT
  refine isBeadFamily_iff.2 ⟨hv', fun a ↦ (isPassingUp_iff_isCrossingUp hv'
    fun e z hz _ ↦ isUprightMember_contractMember hv hu hT a e z hz).2 fun e z hz hm ↦ ?_,
    fun a e z hz hm i j hij ↦ ?_⟩
  · obtain ⟨he, z₀, z₁, -, hz₁, h₀, rfl⟩ := label_contractMember hv hu hT hz
    have hcu : IsCrossingUp c (v a.2) := (isPassingUp_iff_isCrossingUp hv
      fun e z hz _ ↦ hu a.2 e z hz).1 (h.passingUp a.2)
    let f : Canon.Bordism.Ambient (2 + 1) → Canon.Bordism.Ambient (2 + 1) := fun e' ↦
      T (towardsPoint a.1 (lastMiddle (v a.2)) e', a.2) (e'.2 2)
    have hf : Tendsto f (𝓝[(contractMember v T a).base.union] e)
        (𝓝[(v a.2).base.union] f e) := by
      rw [union_contractMember]
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun e' he' ↦
        (slide_mem_of_mem_contractSet hT he').1⟩
      refine (hT.continuousOn ((towardsPoint a.1 (lastMiddle (v a.2)) e, a.2), e.2 2)
        ⟨he.2, he.1 2⟩).comp (f := fun e' : Canon.Bordism.Ambient (2 + 1) ↦
          ((towardsPoint a.1 (lastMiddle (v a.2)) e', a.2), e'.2 2)) ?_
        fun e' he' ↦ ⟨he'.2, he'.1 2⟩
      refine Continuous.continuousWithinAt ?_
      simp only [towardsPoint, timeTowards]
      fun_prop
    filter_upwards [hf.eventually (hcu _ z₁ hz₁ hm), self_mem_nhdsWithin] with e' he' hmem' z' hz'
    obtain ⟨hmem₁, z₀', z₁', -, hz₁', _, rfl⟩ := label_contractMember hv hu hT hz'
    have h' := he' z₁' hz₁'
    simp only [f, (slide_mem_of_mem_contractSet hT he).2,
      (slide_mem_of_mem_contractSet hT hmem₁).2] at h'
    exact h'
  · obtain ⟨he, z₀, z₁, -, hz₁, h₀, rfl⟩ := label_contractMember hv hu hT hz
    by_cases hi : i = 2
    · subst hi
      exact h.avoidsIntervals a.2 _ z₁ hz₁ hm 2 j
        ((slide_mem_of_mem_contractSet hT he).2.symm ▸ hij)
    · have hn := notMem_Icc_of_ne_last hv (startsUpright_of_isUprightMember hu)
        (p := (towardsPoint a.1 (lastMiddle (v a.2)) e, a.2)) he.2 hi j
      simp only [towardsPoint, Function.update_of_ne hi] at hn
      exact hn hij

/-- At time zero nothing moves. -/
theorem contractMember_zero (s : P) : contractMember v T ((0 : I), s) = v s := by
  have hs : contractSet v ((0 : I), s) = (v s).base.union := Set.ext fun e ↦ by
    have htp : towardsPoint ((0 : I) : ℝ) (lastMiddle (v s)) e = e := by
      simp [towardsPoint, timeTowards]
    simp only [contractSet, mem_ofPred_eq, htp]
    refine ⟨And.right, fun he ↦ ⟨fun i ↦ ?_, he⟩⟩
    obtain ⟨G, hG⟩ := hv.isMemberFamily
    have := (isParamFamilyIn_part G hG hv).mem_box (e, s)
      ((Set.ext_iff.1 (fibre_part_eq_union G hG s) e).2 he) i
    rw [← congrFun hG s]
    exact this
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ ?_)) (funext fun e ↦ ?_)
  · change contractSet v ((0 : I), s) = _
    rw [hs, union_eq_part, Subsingleton.elim β 0]
  · by_cases he : e ∈ (v s).base.union
    · obtain ⟨w, -, hwv⟩ := hv.exists_label
      have htp : towardsPoint ((0 : I) : ℝ) (lastMiddle (v s)) e = e := by
        simp [towardsPoint, timeTowards]
      have he' : e ∈ contractSet v ((0 : I), s) := hs ▸ he
      simp only [contractMember, if_pos he', htp]
      have h₀ : (v s).label e = some (w ⟨(e, s), he⟩) := (hwv ⟨(e, s), he⟩).1
      rw [show T (e, s) (e.2 2) = e from hT.self (e, s) he]
      simp only [h₀, Option.bind_some, dif_pos (hu _ _ _ h₀), Option.map_some]
      simp only [Icc.coe_zero, flattenLabel_zero]
      rfl
    · have he' : e ∉ contractSet v ((0 : I), s) := hs ▸ he
      simp only [contractMember, if_neg he', hv.label_eq_none s e he]

/-- At time one all lines are vertical. -/
theorem isVerticalMember_contractMember_one (s : P) :
    IsVerticalMember (contractMember v T ((1 : I), s)) := fun e z hz ↦ by
  obtain ⟨-, z₀, z₁, -, -, h₀, rfl⟩ := label_contractMember hv hu hT hz
  change (flattenLabel ((1 : I) : ℝ) z₀ h₀).1.2 = _
  rw [Icc.coe_one, flattenLabel_one]

/-- Vertical members stay. -/
theorem contractMember_of_isVerticalMember (r : I) {s : P} (hs : IsVerticalMember (v s)) :
    contractMember v T (r, s) = v s := by
  have hup := startsUpright_of_isUprightMember hu
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hbox : ∀ e ∈ (v s).base.union, e ∈ timesInside (v s).base.lo (v s).base.hi :=
    fun e he i ↦ by
      have := (isParamFamilyIn_part G hG hv).mem_box (e, s)
        ((Set.ext_iff.1 (fibre_part_eq_union G hG s) e).2 he) i
      rw [← congrFun hG s]
      exact this
  have hmid : ∀ e ∈ timesInside (v s).base.lo (v s).base.hi,
      (timeTowards r (lastMiddle (v s)) (e.2 2), s) ∈ lastTimes v := fun e he ↦
    timeTowards_mem_Ioo r.2 (lastMiddle_mem hv s) (he 2)
  have hline : ∀ e ∈ timesInside (v s).base.lo (v s).base.hi,
      towardsPoint r (lastMiddle (v s)) e ∈ (v s).base.union →
        T (towardsPoint r (lastMiddle (v s)) e, s) (e.2 2) = e := fun e he he' ↦ by
    refine (hT.of_isVerticalMember hv hup (p := (towardsPoint r (lastMiddle (v s)) e, s)) he' hs
      (he 2)).trans ?_
    simp [towardsPoint]
  have hset : contractSet v (r, s) = (v s).base.union := Set.ext fun e ↦ by
    refine ⟨fun he ↦ hline e he.1 he.2 ▸ (slide_mem_of_mem_contractSet hT he).1,
      fun he ↦ ⟨hbox e he, ?_⟩⟩
    have hm := (hT.mem (e, s) he _ (hmid e (hbox e he))).1
    rw [hT.of_isVerticalMember hv hup (p := (e, s)) he hs (hmid e (hbox e he))] at hm
    exact hm
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ ?_)) (funext fun e ↦ ?_)
  · change contractSet v (r, s) = _
    rw [hset, union_eq_part, Subsingleton.elim β 0]
  · by_cases he : e ∈ (v s).base.union
    · obtain ⟨w, -, hwv⟩ := hv.exists_label
      have he' : e ∈ contractSet v (r, s) := hset ▸ he
      simp only [contractMember, if_pos he']
      have h₀ : (v s).label (towardsPoint r (lastMiddle (v s)) e) = some (w ⟨(_, s), he'.2⟩) :=
        (hwv ⟨(_, s), he'.2⟩).1
      have h₁ : (v s).label e = some (w ⟨(e, s), he⟩) := (hwv ⟨(e, s), he⟩).1
      simp only [hline e he'.1 he'.2, h₀, h₁, Option.bind_some, dif_pos (hu _ _ _ h₀),
        Option.map_some, flattenLabel_of_const _ _ _ (hs _ _ h₀)]
      exact congrArg some (Subtype.ext (Prod.ext rfl ((hs _ _ h₀).trans (hs _ _ h₁).symm)))
    · have he' : e ∉ contractSet v (r, s) := hset ▸ he
      simp only [contractMember, if_neg he', hv.label_eq_none s e he]

omit hv hu hT in
/-- **Upright families contract to vertical lines**, keeping their vertical members and the
colours and heights. -/
theorem exists_contraction [T2Space P] [CompactSpace P] [ContractibleSpace P]
    [LocallyPathConnectedSpace P] (h : IsBeadFamily c v) (hu : ∀ s, IsUprightMember (v s)) :
    ∃ Φ : I × P → TangMember (beadPlane S) K, IsBeadFamily c Φ ∧
      (∀ a, IsUprightMember (Φ a)) ∧ (∀ s, Φ ((0 : I), s) = v s) ∧
      (∀ s, IsVerticalMember (Φ ((1 : I), s))) ∧
      (∀ r s, IsVerticalMember (v s) → Φ (r, s) = v s) ∧
      ∀ a, IsUnbeaded c (v a.2) → IsUnbeaded c (Φ a) := by
  obtain ⟨T, hT⟩ := exists_strandSlide h.isTangFamily (startsUpright_of_isUprightMember hu)
  exact ⟨contractMember v T, isBeadFamily_contractMember h.isTangFamily hu hT h,
    isUprightMember_contractMember h.isTangFamily hu hT, contractMember_zero h.isTangFamily hu hT,
    isVerticalMember_contractMember_one h.isTangFamily hu hT,
    fun r _ hs ↦ contractMember_of_isVerticalMember h.isTangFamily hu hT r hs,
    fun a ha e z hz ↦ by
      obtain ⟨e', z', hz', he⟩ := exists_label_of_contractMember h.isTangFamily hu hT hz
      exact he ▸ ha e' z' hz'⟩

end HigherFusion.Bead

end
