/-
The sheet model with two placements as the data of a tower domain.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.DirectionPlacement
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetHomology
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SlabComponents
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SphereSlices
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.TowerPlacement
import Canon.Lemmas.FloerApplications.HaydenSundberg.SheetCover

/-!
# The tower model of the sheet

On the sphere of directions the slab and the column of the sheet model, the function of thin tubes
pulled back by a placement and nested in the slab, and two placements make a model of a tower
domain.  Its slices are connected and strands of the tubes through the bores give the generators
of their first homology; the inner slab of balls round the tubes has no first homology.

## Main definitions and results

* `FarFloer.HaydenSundberg.IsSheetPlacement`, `FarFloer.HaydenSundberg.IsDeep`;
* `FarFloer.HaydenSundberg.SheetData.middleFun`;
* `FarFloer.HaydenSundberg.IsDeep.isTowerModel`, `FarFloer.HaydenSundberg.IsDeep.slices`;
* `FarFloer.HaydenSundberg.IsDeep.low`, `FarFloer.HaydenSundberg.deep_slab`.
-/

open AlgebraicTopology CategoryTheory Set Filter Metric Knot
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

open SingularHomology

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The first integral homology functor. -/
private abbrev F₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- A set of directions. -/
private abbrev dirs (F : E4 → ℝ) (c : ℝ) : Set E4 :=
  sphere (0 : E4) 1 ∩ {u | F u < c}

/-- A map that is, with its inverse, defined on the placed region of a sheet model and still
outside the middle of the thin sheet. -/
structure IsSheetPlacement (S : SheetData) (ι ι' : E3 → E3) : Prop where
  /-- The image is open. -/
  isOpen : IsOpen (ι '' S.modelRegion)
  /-- Outside the middle nothing moves. -/
  still : EqOn ι id S.outerSet ∧ EqOn ι' id S.outerSet
  /-- The map. -/
  map : ∀ x ∈ S.modelRegion, ι' (ι x) = x ∧ ContDiffAt ℝ ∞ ι x
  /-- The inverse. -/
  map' : ∀ y ∈ ι '' S.modelRegion, ι' y ∈ S.modelRegion ∧ ι (ι' y) = y ∧ ContDiffAt ℝ ∞ ι' y

/-- A function of thin tubes inside the placed outer slab. -/
structure IsDeep (S : SheetData) (ι : E3 → E3) (b : E3 → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ b
  /-- It is positive. -/
  pos : ∀ y, 0 < b y
  /-- It is `3` near infinity. -/
  const : ∃ K, IsCompact K ∧ ∀ y ∉ K, b y = 3
  /-- The level `1` is regular. -/
  regular : ∀ y, b y = 1 → fderiv ℝ b y ≠ 0
  /-- The tubes lie deep in the placed slab. -/
  deep : ∀ y, b y < 3 → ∃ p, S.slabFun p < 3/2 ∧ ι p = y

namespace SheetData

variable (S : SheetData)

open scoped Classical in
/-- The tubes pulled back to the model. -/
def pulledTubes (ι : E3 → E3) (b : E3 → ℝ) (p : E3) : ℝ :=
  if p ∈ S.modelRegion then b (ι p) else 3

/-- The function of the middle column: the pulled back tubes nested in the slab. -/
def middleFun (ι : E3 → E3) (b : E3 → ℝ) : E3 → ℝ :=
  nested S.slabFun (S.pulledTubes ι b)

variable {S}

namespace IsGood

variable (H : S.IsGood)

include H in
/-- The placed region is open. -/
theorem isOpen_modelRegion : IsOpen S.modelRegion :=
  H.isOpen_outerSet.union (isOpen_iUnion fun i => isOpen_boreSet i)

include H in
/-- **Near infinity slab and column take the least value.** -/
theorem exists_compact_const :
    ∃ K, IsCompact K ∧ S.outerSetᶜ ⊆ K ∧ ∀ p ∉ K, S.colFun p = 1/2 ∧ S.slabFun p = 1/2 := by
  have hlen := H.len_pos
  let I := Icc (S.mid - 2 * S.len) (S.mid + 2 * S.len)
  let Z := (fun p : ℝ × ℝ => S.L p.1 + p.2 * S.B p.1) '' (I ×ˢ Icc (-2 : ℝ) 2)
  have hI : IsCompact I := isCompact_Icc
  have hZ : IsCompact Z := (hI.prod isCompact_Icc).image
    ((H.contDiff_L.continuous.comp continuous_fst).add
      (continuous_snd.mul (H.contDiff_B.continuous.comp continuous_fst)))
  let B := (fun q : ℝ × ℝ × ℝ => S.point q.1 q.2) '' (Icc (-2 : ℝ) 2 ×ˢ (I ×ˢ Z))
  have hB : IsCompact B := (isCompact_Icc.prod (hI.prod hZ)).image H.continuous_point
  refine ⟨B ∪ S.outerSetᶜ, hB.union H.isCompact_compl_outerSet, subset_union_right,
    fun p hp => ?_⟩
  have hout : 4 ≤ S.across p ^ 2 ∨ 4 ≤ S.outerQ (sheetPlane p) := by
    by_contra hn
    simp only [not_or, not_le] at hn
    obtain ⟨hu, hE⟩ := hn
    set v := sheetPlane p
    simp only [outerQ] at hE
    set a := (v.1 - S.mid) / S.len
    set b := (v.2 - S.L v.1) / S.B v.1
    have ha : a * S.len = v.1 - S.mid := div_mul_cancel₀ _ hlen.ne'
    have hb : b * S.B v.1 = v.2 - S.L v.1 := div_mul_cancel₀ _ (H.B_pos _).ne'
    have hu' : |S.across p| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have ha' : |a| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hb' : |b| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [abs_le] at hu' ha' hb'
    have hy : v.1 ∈ I := ⟨by nlinarith, by nlinarith⟩
    exact hp (Or.inl ⟨(S.across p, v), ⟨⟨hu'.1, hu'.2⟩, hy, (v.1, b), ⟨hy, hb'.1, hb'.2⟩,
      show S.L v.1 + b * S.B v.1 = v.2 by linarith⟩, H.point_across p⟩)
  simp only [colFun, slabFun, sheetBump, Function.comp_apply]
  rcases hout with h | h
  · rw [hump_eq_zero (by norm_num) h, hump_eq_zero (by norm_num) (by linarith)]
    norm_num
  · have hcol : S.colPlanar (sheetPlane p) = 0 := by
      rw [colPlanar, holed, hump_eq_zero (by norm_num) h,
        Finset.sum_eq_zero fun i _ => hump_eq_zero (by norm_num) (not_lt.1 fun hi => ?_), sub_zero]
      linarith [H.inside (Fin.castLE (by omega) i) (sheetPlane p) (by linarith)]
    have hslab : S.slabPlanar (sheetPlane p) = 0 := by
      rw [slabPlanar, holed, hump_eq_zero (by norm_num) (by linarith),
        Finset.sum_eq_zero fun i _ => hump_eq_zero (by norm_num) (not_lt.1 fun hi => ?_), sub_zero]
      linarith [H.inside i (sheetPlane p) (by linarith)]
    rw [hcol, hslab]
    norm_num

end IsGood

end SheetData

section placement

variable {S : SheetData} (H : S.IsGood) {ι ι' : E3 → E3} (P : IsSheetPlacement S ι ι')
  {b : E3 → ℝ} (D : IsDeep S ι b)

include H P in
/-- A placement as a diffeomorphism of open sets of directions. -/
theorem IsSheetPlacement.isDirDiffeo :
    IsDirDiffeo (dirSet S.modelRegion) (dirSet (ι '' S.modelRegion)) (sphereMap ι)
      (sphereMap ι') :=
  isDirDiffeo_sphereMap H.isOpen_modelRegion P.isOpen H.isCompact_compl_outerSet
    (fun _ hx => Or.inl (not_not.1 hx))
    (fun x hx => ⟨x, Or.inl (not_not.1 hx), P.still.1 (not_not.1 hx)⟩)
    (fun _ hx => ⟨P.still.1 (not_not.1 hx), P.still.2 (not_not.1 hx)⟩)
    (fun x hx => ⟨mem_image_of_mem ι hx, P.map x hx⟩) P.map'

include H P D in
/-- Where the pulled back tubes are small the slab is deep. -/
theorem IsDeep.slabFun_le {p : E3} (h : S.pulledTubes ι b p < 3) : S.slabFun p < 3/2 := by
  rw [SheetData.pulledTubes] at h
  split_ifs at h with hp
  · obtain ⟨q, hq, he⟩ := D.deep _ h
    have hqR := H.mem_modelRegion_of_slabFun_lt (show S.slabFun q < 7/2 by linarith)
    rwa [show p = q by rw [← (P.map p hp).1, ← he, (P.map q hqR).1]]
  · exact absurd h (lt_irrefl _)

include H P D in
/-- The nesting condition. -/
theorem IsDeep.nested_cond (p : E3) : S.pulledTubes ι b p ≤ 7/5 → S.slabFun p ≤ 3/2 := fun h =>
  (D.slabFun_le H P (by linarith)).le

include H P D in
/-- In the placed region the pulled back tubes are smooth. -/
theorem IsDeep.pulled_eventuallyEq {p : E3} (hp : p ∈ S.modelRegion) :
    S.pulledTubes ι b =ᶠ[𝓝 p] b ∘ ι ∧ ContDiffAt ℝ ∞ (S.pulledTubes ι b) p := by
  have he : S.pulledTubes ι b =ᶠ[𝓝 p] b ∘ ι :=
    mem_of_superset (H.isOpen_modelRegion.mem_nhds hp) fun q hq => if_pos hq
  exact ⟨he, (D.contDiff.contDiffAt.comp p (P.map p hp).2).congr_of_eventuallyEq he⟩

include H P D in
/-- The middle function is smooth. -/
theorem IsDeep.contDiff_middleFun : ContDiff ℝ ∞ (S.middleFun ι b) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge (S.slabFun p) (7/2) with h | h
  · exact contDiffAt_nested H.contDiff_slabFun.contDiffAt
      (D.pulled_eventuallyEq H P (H.mem_modelRegion_of_slabFun_lt h)).2
  · refine H.contDiff_slabFun.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [H.contDiff_slabFun.continuous.continuousAt.eventually_const_lt
      (show (9/5 : ℝ) < S.slabFun p by linarith)] with q hq
    exact nested_eq_outer hq.le

include H P D in
/-- The levels of the middle function are regular. -/
theorem IsDeep.fderiv_middleFun_ne_zero {p : E3}
    (h : S.middleFun ι b p = 1 ∨ S.middleFun ι b p = 2) :
    fderiv ℝ (S.middleFun ι b) p ≠ 0 := by
  refine fderiv_nested_ne_zero (p := id) continuousAt_id
    H.contDiff_slabFun.continuous.continuousAt
    (D.contDiff_middleFun H P).continuous.continuousAt
    (Eventually.of_forall (D.nested_cond H P)) (fun h1 => ?_)
    (fun h2 => H.fderiv_slabFun_ne_zero h2) h
  have hp : p ∈ S.modelRegion := H.mem_modelRegion_of_slabFun_lt
    (by linarith [D.slabFun_le H P (p := p) (lt_of_eq_of_lt h1 (by norm_num))])
  have he := (D.pulled_eventuallyEq H P hp).1
  have hb : b (ι p) = 1 := he.eq_of_nhds.symm.trans h1
  show fderiv ℝ (S.pulledTubes ι b) p ≠ 0
  rw [he.fderiv_eq]
  intro h0
  obtain ⟨hR, hy, hs⟩ := P.map' (ι p) (mem_image_of_mem ι hp)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : HasFDerivAt (b ∘ ι) (0 : E3 →L[ℝ] ℝ) p := h0 ▸
    (((D.contDiff.differentiable hn _).comp p ((P.map p hp).2.differentiableAt hn))).hasFDerivAt
  have hd' : HasFDerivAt ((b ∘ ι) ∘ ι') (0 : E3 →L[ℝ] ℝ) (ι p) := by
    have := HasFDerivAt.comp (ι p) (by rw [(P.map p hp).1]; exact hd)
      (hs.differentiableAt hn).hasFDerivAt
    rwa [ContinuousLinearMap.zero_comp] at this
  have hev : b =ᶠ[𝓝 (ι p)] (b ∘ ι) ∘ ι' :=
    mem_of_superset (P.isOpen.mem_nhds (mem_image_of_mem ι hp)) fun y hy =>
      show b y = b (ι (ι' y)) by rw [(P.map' y hy).2.1]
  exact D.regular _ hb ((hd'.congr_of_eventuallyEq hev).fderiv)

include H P D in
/-- Near infinity the middle function is `3/2`. -/
theorem IsDeep.middleFun_const :
    ∃ K, IsCompact K ∧ ∀ p ∉ K, S.middleFun ι b p = 3/2 := by
  obtain ⟨K₁, hK₁, hsub, hc⟩ := H.exists_compact_const
  obtain ⟨K₂, hK₂, hb⟩ := D.const
  refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun p hp => ?_⟩
  simp only [mem_union, not_or] at hp
  have hout : p ∈ S.outerSet := not_not.1 fun h => hp.1 (hsub h)
  have hb3 : S.pulledTubes ι b p = 3 := by
    rw [SheetData.pulledTubes, if_pos (show p ∈ S.modelRegion from Or.inl hout),
      P.still.1 hout]
    exact hb p hp.2
  rw [SheetData.middleFun, nested, (hc p hp.1).2, hb3, nestedWeight_eq_zero (by norm_num),
    flattened, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

variable {ι₁ ι₁' : E3 → E3} (Q : IsSheetPlacement S ι₁ ι₁')

include H P D Q in
/-- **The sheet with two placements is a tower model.** -/
theorem IsDeep.isTowerModel :
    IsTowerModel (1/20) (sphereFun (1/2) S.slabG) (sphereFun (3/2) (S.middleFun ι b))
      (sphereFun (1/2) S.colFun) (dirSet S.modelRegion) (dirSet (ι '' S.modelRegion))
      (dirSet (ι₁ '' S.modelRegion)) (sphereMap ι) (sphereMap ι') (sphereMap ι₁)
      (sphereMap ι₁') := by
  obtain ⟨K₁, hK₁, -, hc⟩ := H.exists_compact_const
  obtain ⟨K₂, hK₂, hk⟩ := D.middleFun_const H P
  have hg : ∀ p ∉ K₁, S.slabG p = 1/2 := fun p hp => by
    rw [H.slabG_eq_colFun (Or.inr (by linarith [(hc p hp).1])), (hc p hp).1]
  have hrange : ∀ p, S.middleFun ι b p ∈ Ioo (0 : ℝ) 4 := fun p =>
    nested_mem_Ioo ⟨by linarith [(H.slabFun_mem p).1], by linarith [(H.slabFun_mem p).2]⟩ (by
      rw [SheetData.pulledTubes]
      split_ifs
      exacts [D.pos _, by norm_num])
  refine
    { pos := by norm_num, small := by norm_num, contDiff := ?_, range := ?_, regular := ?_
      regular_top := ?_, mid := ?_, top := ?_
      first := P.isDirDiffeo H, second := Q.isDirDiffeo H, subset := ?_ }
  · intro u hu F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    exacts [contDiffAt_sphereFun H.contDiff_slabG hK₁ hg hu,
      contDiffAt_sphereFun (D.contDiff_middleFun H P) hK₂ hk hu,
      contDiffAt_sphereFun H.contDiff_colFun hK₁ (fun p hp => (hc p hp).1) hu]
  · intro u _ F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    exacts [sphereFun_mem (by norm_num) H.slabG_mem, sphereFun_mem (by norm_num) hrange,
      sphereFun_mem (by norm_num) fun p =>
        ⟨by linarith [(H.colFun_mem p).1], by linarith [(H.colFun_mem p).2]⟩]
  · intro u hu F hF hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl <;> rcases hv with hv | hv
    exacts [fderiv_sphereFun_comp_ne_zero H.contDiff_slabG (by norm_num)
        (fun p hp => H.fderiv_slabG_ne_zero (Or.inl hp)) hu hv,
      fderiv_sphereFun_comp_ne_zero H.contDiff_slabG (by norm_num)
        (fun p hp => H.fderiv_slabG_ne_zero (Or.inr hp)) hu hv,
      fderiv_sphereFun_comp_ne_zero (D.contDiff_middleFun H P) (by norm_num)
        (fun p hp => D.fderiv_middleFun_ne_zero H P (Or.inl hp)) hu hv,
      fderiv_sphereFun_comp_ne_zero (D.contDiff_middleFun H P) (by norm_num)
        (fun p hp => D.fderiv_middleFun_ne_zero H P (Or.inr hp)) hu hv]
  · exact fun u hu hv =>
      fderiv_sphereFun_comp_ne_zero H.contDiff_colFun (by norm_num)
        (fun p hp => H.fderiv_colFun_ne_zero hp) hu hv
  · intro u hu
    rcases eq_pole_or_stereoInv hu with h | ⟨p, rfl⟩
    · rw [sphereFun_of_pole hu h, sphereFun_of_pole hu h]
      norm_num
    · rw [sphereFun_stereoInv, sphereFun_stereoInv, SheetData.middleFun, SheetData.slabG]
      rcases lt_or_ge (S.slabFun p) (9/5) with hs | hs
      · exact Or.inr (Or.inl ⟨by linarith [nested_lt (b := S.colFun) hs],
          by linarith [nested_lt (b := S.pulledTubes ι b) hs]⟩)
      · exact Or.inl (by rw [nested_eq_outer hs, nested_eq_outer hs])
  · intro u hu hlt
    rcases eq_pole_or_stereoInv hu with h | ⟨p, rfl⟩
    · exact ⟨by rw [sphereFun_of_pole hu h, sphereFun_of_pole hu h],
        (mem_dirSet_iff hu).2 (Or.inl h), sphereMap_of_pole hu h, sphereMap_of_pole hu h⟩
    · rw [sphereFun_stereoInv, sphereFun_stereoInv] at hlt ⊢
      have he : S.slabG p = S.colFun p :=
        H.slabG_eq_colFun (hlt.imp (fun h => by linarith) fun h => by linarith)
      have hout : p ∈ S.outerSet := H.mem_outerSet_of_colFun_lt
        (by rcases hlt with h | h <;> linarith)
      exact ⟨he, (mem_dirSet_iff hu).2 (Or.inr ⟨p, Or.inl hout, rfl⟩),
        by rw [sphereMap_stereoInv, P.still.1 hout]; rfl,
        by rw [sphereMap_stereoInv, Q.still.1 hout]; rfl⟩
  · intro u hu hle
    rcases eq_pole_or_stereoInv hu with h | ⟨p, rfl⟩
    · exact (mem_dirSet_iff hu).2 (Or.inl h)
    · refine (mem_dirSet_iff hu).2 (Or.inr ⟨p, H.mem_modelRegion_of_slabFun_lt ?_, rfl⟩)
      rw [sphereFun_stereoInv, sphereFun_stereoInv, SheetData.middleFun, SheetData.slabG] at hle
      by_contra hn
      rw [nested_eq_outer (by linarith), nested_eq_outer (by linarith)] at hle
      rcases hle with h | h <;> linarith

include H P D in
/-- **The carried middle function is that of the tubes where one of them is small**, and then the
direction is a placed point deep in the slab. -/
theorem IsDeep.transport_middle {u : E4} (hu : ‖u‖ = 1)
    (h : transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b)) u < 11/10 ∨ sphereFun 3 b u < 11/10) :
    transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b)) u = sphereFun 3 b u ∧
      ∃ y ∈ ι '' S.modelRegion, b y < 11/10 ∧ u = stereoInv y := by
  have hδ : (0 : ℝ) < 1/20 := by norm_num
  have main : ∀ y ∈ ι '' S.modelRegion, S.pulledTubes ι b (ι' y) = b y := fun y hy => by
    obtain ⟨hR, he, -⟩ := P.map' y hy
    rw [SheetData.pulledTubes, if_pos hR, he]
  have small : ∀ y ∈ ι '' S.modelRegion, b y < 11/10 →
      transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b)) (stereoInv y) = b y := fun y hy hb => by
    have hv := norm_coe_stereoInv y
    have hm : S.middleFun ι b (ι' y) = b y := by
      rw [← main y hy] at hb ⊢
      exact nested_eq_inner hb.le (by linarith [D.nested_cond H P (ι' y) (by linarith)])
    rw [IsDirDiffeo.transport_apply hv ((mem_dirSet_iff hv).2 (Or.inr ⟨y, hy, rfl⟩)),
      sphereMap_stereoInv, sphereFun_stereoInv, hm, capThree_of_le hδ (by linarith)]
  rcases h with h | h
  · obtain ⟨hU, -, he, -, -, -⟩ := (P.isDirDiffeo H).of_transport_lt
      (F := sphereFun (3/2) (S.middleFun ι b)) hδ (by norm_num) hu (by linarith)
    rcases (mem_dirSet_iff hu).1 hU with h3 | ⟨y, hy, rfl⟩
    · rw [he, sphereMap_of_pole hu h3, sphereFun_of_pole hu h3] at h
      norm_num at h
    · rw [he, sphereMap_stereoInv, sphereFun_stereoInv] at h
      obtain ⟨hb, -⟩ := eq_inner_of_nested_lt (D.nested_cond H P (ι' y)) h
      rw [main y hy] at hb
      exact ⟨(small y hy hb).trans sphereFun_stereoInv.symm, y, hy, hb, rfl⟩
  · obtain ⟨y, rfl, hb⟩ := exists_of_sphereFun_lt hu (by norm_num) h
    obtain ⟨p, hp, rfl⟩ := D.deep y (by linarith)
    have hy := mem_image_of_mem ι (H.mem_modelRegion_of_slabFun_lt (p := p) (by linarith))
    exact ⟨(small _ hy hb).trans sphereFun_stereoInv.symm, _, hy, hb, rfl⟩

include H P D in
/-- The middle column of the model consists of the points that go to the tubes. -/
theorem IsDeep.middleFun_lt_one_iff {p : E3} :
    S.middleFun ι b p < 1 ↔ p ∈ S.modelRegion ∧ b (ι p) < 1 := by
  rw [SheetData.middleFun, nested_lt_one_iff (D.nested_cond H P p), SheetData.pulledTubes]
  split_ifs with h <;> simp [h]

include H P D in
/-- **The placed middle column consists of the directions of the tubes.** -/
theorem IsDeep.dirs_transport_middle :
    dirs (transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b))) 1 =
      (fun y : E3 => (stereoInv y : E4)) '' {y | b y < 1} := by
  refine Set.ext fun u => ⟨fun ⟨hu, h⟩ => ?_, ?_⟩
  · have h : _ < (1 : ℝ) := h
    obtain ⟨he, y, -, -, rfl⟩ := D.transport_middle H P (mem_sphere_zero_iff_norm.1 hu)
      (Or.inl (by linarith))
    rw [he, sphereFun_stereoInv] at h
    exact ⟨y, h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy : b y < 1 := hy
    obtain ⟨he, -⟩ := D.transport_middle H P (norm_coe_stereoInv y)
      (Or.inr (by rw [sphereFun_stereoInv]; linarith))
    exact ⟨(stereoInv y).2, show _ < (1 : ℝ) by rw [he, sphereFun_stereoInv]; exact hy⟩

include H P D in
/-- **The hypothesis on the inner slab of a tower**: a function that is the tubes where one of them
is small and a map that is there the composite of the placements agree with the middle. -/
theorem IsDeep.low {e : E3 → ℝ} (he : ∀ y, e y < 11/10 ∨ b y < 11/10 → e y = b y) {χ : E3 → E3}
    (hχ : ∀ y, b y < 11/10 → χ y = ι₁ (ι' y)) :
    ∀ u, ‖u‖ = 1 → sphereFun 3 e u < 1 + 1/20 ∨
      transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
        (sphereFun (3/2) (S.middleFun ι b)) u < 1 + 1/20 →
      sphereFun 3 e u = transport (1/20) (dirSet (ι '' S.modelRegion)) (sphereMap ι')
          (sphereFun (3/2) (S.middleFun ι b)) u ∧
        sphereMap χ u = sphereMap ι₁ (sphereMap ι' u) := by
  intro u hu h
  have hb : sphereFun 3 b u < 11/10 ∨ transport (1/20) (dirSet (ι '' S.modelRegion))
      (sphereMap ι') (sphereFun (3/2) (S.middleFun ι b)) u < 11/10 := by
    rcases h with h | h
    · obtain ⟨y, rfl, hy⟩ := exists_of_sphereFun_lt hu (by norm_num) h
      rw [sphereFun_stereoInv]
      exact Or.inl (by linarith [he y (Or.inl (by linarith))])
    · exact Or.inr (by linarith)
  obtain ⟨hT, y, -, hy, rfl⟩ := D.transport_middle H P hu hb.symm
  rw [hT, sphereFun_stereoInv, sphereFun_stereoInv, sphereMap_stereoInv, sphereMap_stereoInv,
    sphereMap_stereoInv, hχ y hy]
  exact ⟨he y (Or.inr hy), rfl⟩

include H P D Q in
/-- **The slices of the model**: the two outer ones are connected, and the columns generate the
first homology of the slab when strands of the tubes pass each bore once. -/
theorem IsDeep.slices {σ L : Type} [Fintype σ] [Fintype L] [DecidableEq L] (strand : σ → Fin 2)
    (p q : σ → E3) (hp : ∀ s, 0 < S.across (p s)) (hq : ∀ s, S.across (q s) < 0)
    (hstrand : ∀ s, JoinedIn
      ({x | S.middleFun ι b x < 1} ∩ S.bore (![2, 3] (strand s))) (p s) (q s))
    (rep : L → E3) (src tgt : σ → L)
    (hsrc : ∀ s, JoinedIn ({x | S.middleFun ι b x < 1} ∩ S.core) (p s) (rep (src s)))
    (htgt : ∀ s, JoinedIn ({x | S.middleFun ι b x < 1} ∩ S.core) (q s) (rep (tgt s)))
    (w : Fin 2 → σ → ℤ)
    (hcount : ∀ i j, ∑ s, (if strand s = i then w j s else 0) = if i = j then 1 else 0)
    (hclose : ∀ j l, ∑ s, (if src s = l then w j s else 0) = ∑ s, if tgt s = l then w j s else 0) :
    PathConnectedSpace (dirs (sphereFun (1/2) S.colFun) 1) ∧
      PathConnectedSpace (dirs (sphereFun (1/2) S.slabG) 2) ∧
      ∀ x, ∃ a c, (F₁.map (subspaceInclusion (D.isTowerModel H P Q).top_column_subset)).hom a +
        (F₁.map (subspaceInclusion (D.isTowerModel H P Q).column_subset)).hom c = x := by
  obtain ⟨K, hK, -, hc⟩ := H.exists_compact_const
  have hg : ∀ x ∉ K, S.slabG x = 1/2 := fun x hx => by
    rw [H.slabG_eq_colFun (Or.inr (by linarith [(hc x hx).1])), (hc x hx).1]
  have heq : {x | S.slabG x < 2} = {x | S.slabFun x < 2} := Set.ext fun x => nested_lt_two_iff
  have hM : {x | S.middleFun ι b x < 1} ⊆ {x | S.slabFun x < 2} := fun x hx => by
    have h := (nested_lt_one_iff (D.nested_cond H P x)).1 hx
    show S.slabFun x < 2
    linarith [D.nested_cond H P x (by linarith)]
  have hC : {x | S.colFun x < 1} ⊆ {x | S.slabFun x < 2} := fun x hx => by
    have hx : S.colFun x < 1 := hx
    show S.slabFun x < 2
    linarith [H.slabFun_le_of_colFun_le (p := x) (by linarith)]
  have hW : IsPathConnected {x | S.slabG x < 2} := heq ▸ H.isPathConnected_slab
  refine ⟨(sphere_slice hK (fun x hx => (hc x hx).1) (by norm_num) H.isPathConnected_column).1,
    (sphere_slice hK hg (by norm_num) hW).1, fun x => ?_⟩
  refine exists_add_eq_sphere hK hg (by norm_num) hW (heq ▸ hC) (heq ▸ hM) _ _
    (fun y hy => stereoInv_mem_slice hy) (fun y hy => stereoInv_mem_slice hy) ?_ x
  have hgen := H.exists_add_eq_slab (K := {x | S.middleFun ι b x < 1})
    (isOpen_lt (D.contDiff_middleFun H P).continuous continuous_const) hM strand p q hp hq
    hstrand rep src tgt hsrc htgt w hcount hclose hC
  have key : ∀ {T T' : Set E3} (_ : T = T') {A B : Set E3} {hA : A ⊆ T} {hB : B ⊆ T}
      {hA' : A ⊆ T'} {hB' : B ⊆ T'},
      (∀ z, ∃ a c, (F₁.map (subspaceInclusion hA)).hom a +
        (F₁.map (subspaceInclusion hB)).hom c = z) →
      ∀ z, ∃ a c, (F₁.map (subspaceInclusion hA')).hom a +
        (F₁.map (subspaceInclusion hB')).hom c = z := by
    rintro T _ rfl _ _ _ _ _ _ h
    exact h
  exact key heq.symm hgen

end placement

/-- The embedding of space in four-space by directions. -/
theorem isEmbedding_coe_stereoInv : Topology.IsEmbedding fun x : E3 => (stereoInv x : E4) :=
  Topology.IsEmbedding.subtypeVal.comp isOpenEmbedding_stereoInv.isEmbedding

/-- **The inner slab of balls**: where the level set below `2` of `e` is convex pieces,
carried by a homeomorphism, and the tubes below `1` a connected piece in each, the slab has no
first homology and its components are those of the middle column. -/
theorem deep_slab {e b : E3 → ℝ} {k : E4 → ℝ} {X' X : E3 → E3} (hX' : Continuous X')
    (hX : Continuous X) (hl : ∀ y, X (X' y) = y) {κ : Type*} [Fintype κ] [Nonempty κ]
    (B : κ → Set E3) (hBo : ∀ i, IsOpen (B i)) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hcov : ∀ y, e y < 2 → ∃ i, X' y ∈ B i) (hsub : ∀ y, b y < 1 → e y < 2)
    (hconv : ∀ i, Convex ℝ (X' '' {y | e y < 2} ∩ B i) ∧
      IsPathConnected ({y | b y < 1} ∩ X' ⁻¹' B i))
    (hk : dirs k 1 = (fun y : E3 => (stereoInv y : E4)) '' {y | b y < 1}) :
    Subsingleton (F₁.obj (TopCat.of (dirs (sphereFun 3 e) 2))) ∧
      (∀ u ∈ dirs k 1, ∀ v ∈ dirs k 1, JoinedIn (dirs (sphereFun 3 e) 2) u v →
        JoinedIn (dirs k 1) u v) ∧
      ∀ u ∈ dirs (sphereFun 3 e) 2, ∃ v ∈ dirs k 1, JoinedIn (dirs (sphereFun 3 e) 2) u v := by
  let f : E3 → E4 := fun y => stereoInv y
  let P : Set E3 → Set E4 := fun B => {u | u 3 ≠ 1 ∧ stereoProj u ∈ X' ⁻¹' B}
  have hP : ∀ {B}, IsOpen B → IsOpen (P B) := fun {B} h =>
    ContinuousOn.isOpen_inter_preimage (f := stereoProj) (s := {u : E4 | u 3 ≠ 1})
      (fun u hu => (contDiffAt_stereoProj hu).continuousAt.continuousWithinAt)
      (isOpen_ne_fun (by fun_prop) continuous_const) (h.preimage hX')
  have hmem : ∀ {B y}, f y ∈ P B ↔ X' y ∈ B := fun {B y} => by
    simp only [P, f, mem_ofPred_eq, stereoProj_stereoInv, mem_preimage,
      stereoInv_apply_three_ne_one, ne_eq, not_false_iff, true_and]
  have hD : dirs (sphereFun 3 e) 2 = f '' {y | e y < 2} := Set.ext fun u =>
    ⟨fun ⟨hu, h⟩ => by
      obtain ⟨y, rfl, hy⟩ := exists_of_sphereFun_lt (mem_sphere_zero_iff_norm.1 hu)
        (by norm_num) h
      exact ⟨y, hy, rfl⟩,
    by rintro ⟨y, hy, rfl⟩; exact stereoInv_mem_slice hy⟩
  have hin : ∀ (T : Set E3) B, f '' T ∩ P B = f '' (T ∩ X' ⁻¹' B) := fun T B =>
    Set.ext fun u => ⟨by
      rintro ⟨⟨y, hy, rfl⟩, h⟩
      exact ⟨y, ⟨hy, hmem.1 h⟩, rfl⟩,
    by
      rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hmem.2 h⟩⟩
  have hpc : ∀ i, IsSimplyConnected (dirs (sphereFun 3 e) 2 ∩ P (B i)) ∧
      IsPathConnected (dirs k 1 ∩ P (B i)) := fun i => by
    obtain ⟨hc, hp⟩ := hconv i
    refine ⟨?_, by rw [hk, hin]; exact hp.image isEmbedding_coe_stereoInv.continuous⟩
    rw [hD, hin]
    obtain ⟨z, hz⟩ := hp.nonempty
    have := hc.contractibleSpace ⟨X' z, ⟨z, hsub z hz.1, rfl⟩, hz.2⟩
    have himg : {y | e y < 2} ∩ X' ⁻¹' B i = X '' (X' '' {y | e y < 2} ∩ B i) := by
      ext y
      refine ⟨fun ⟨h, h'⟩ => ⟨X' y, ⟨⟨y, h, rfl⟩, h'⟩, hl y⟩, ?_⟩
      rintro ⟨_, ⟨⟨y', h, rfl⟩, h'⟩, rfl⟩
      rw [hl]
      exact ⟨h, h'⟩
    let g : ↥({y | e y < 2} ∩ X' ⁻¹' B i) ≃ₜ ↥(X' '' {y | e y < 2} ∩ B i) :=
      { toFun := fun y => ⟨X' y, ⟨y, y.2.1, rfl⟩, y.2.2⟩
        invFun := fun w => ⟨X w, himg ▸ ⟨w, w.2, rfl⟩⟩
        left_inv := fun y => Subtype.ext (hl y)
        right_inv := fun w => Subtype.ext (by
          obtain ⟨⟨y', -, he⟩, -⟩ := w.2
          show X' (X w) = w
          rw [← he, hl])
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have := ((isEmbedding_coe_stereoInv.homeomorphImage _).symm.trans g).contractibleSpace
    exact show SimplyConnectedSpace _ from inferInstance
  refine slab_of_pieces (fun i => P (B i)) (fun u hu => ?_) (fun i => hP (hBo i)) ?_ ?_
    (fun i => (hpc i).1) fun i => (hpc i).2
  · rw [hk] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    exact stereoInv_mem_slice (hsub y hy)
  · exact fun i j h => disjoint_left.2 fun u hu hu' => disjoint_left.1 (hB h) hu.2 hu'.2
  · rw [hD]
    rintro _ ⟨y, hy, rfl⟩
    exact mem_iUnion.2 ((hcov y hy).imp fun _ => hmem.2)

end FarFloer.HaydenSundberg

end
