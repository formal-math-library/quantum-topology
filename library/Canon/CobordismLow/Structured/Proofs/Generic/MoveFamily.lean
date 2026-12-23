import Canon.CobordismLow.Structured.Proofs.Generic.Move
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting

/-!
# Moved families with fields

A family of bordisms with a field, moved by a small move supported over a compact part of its box
which keeps it submersive over the intervals, is a family with a field of the same kind: the
values are moved by the derivative.  Moving commutes with pullbacks.

## Main definitions

* `CobordismLow.Generic.IsChartBound`, `CobordismLow.Generic.Move.Fits`.
* `CobordismLow.Generic.Move.moveField`: the moved family with its field.

## Main results

* `CobordismLow.Generic.pullField_moveField`, `CobordismLow.Generic.moveField_eq_self`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.Generic

open DimensionOne (pullFamily pullPoint pullTangentField pullField)

variable {n m N : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory} {D : FieldType n}

/-- `N` coordinates suffice for a family: its points vanish beyond and its parts and their union
are fibrewise submanifolds there. -/
structure IsChartBound (σ : BordismFamily n m k a.len) (N : ℕ) : Prop where
  zero : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0
  part : ∀ β, IsFibrewiseSubmanifold n (inclPoint N ⁻¹' σ.part β)
  total : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' σ.total)

/-- Some number of coordinates suffices. -/
theorem exists_isChartBound (σ : BordismFamily n m k a.len) : ∃ N, IsChartBound σ N := by
  obtain ⟨N, hN⟩ := σ.isBordismFamily_total.exists_chart_le
  choose M hM using fun β => (σ.isBordismFamily β).exists_chart_le
  have h : N ≤ N + Finset.univ.sup M := Nat.le_add_right _ _
  exact ⟨N + Finset.univ.sup M, (hN _ h).1, fun β =>
    ((hM β) _ ((Finset.le_sup (Finset.mem_univ β)).trans (Nat.le_add_left _ _))).2, (hN _ h).2⟩

/-- The same coordinates suffice for pullbacks. -/
theorem IsChartBound.pull {σ : BordismFamily n m k b.len} (h : IsChartBound σ N)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    IsChartBound (pullFamily u σ) N where
  zero p hp := h.zero (pullPoint u σ ⟨p, hp⟩).1 (pullPoint u σ ⟨p, hp⟩).2
  part β := (h.part β).preimage u.continuous
  total := by
    convert h.total.preimage u.continuous using 1
    ext q
    simp only [BordismFamily.total, pullFamily, mem_preimage, mem_iUnion]
    rfl

namespace Move

section Image

variable {M : Set (Point n a.len)} (F : Move n N (TopologicalSimplex a.len))

/-- The image in the first coordinates is the image by the move there. -/
theorem inclPoint_preimage_image (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) :
    inclPoint N ⁻¹' (F.apply '' M) = (fun q => (F.chartMap q, q.2)) '' (inclPoint N ⁻¹' M) := by
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
    rw [F.apply_inclPoint] at hpx
    exact ⟨q, hp, inclPoint_injective hpx⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, F.apply_inclPoint q⟩

/-- The moved set vanishes beyond the first coordinates. -/
theorem zero_image (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0) :
    ∀ p ∈ F.apply '' M, ∀ j, N ≤ j → p.1.1 j = 0 := by
  rintro _ ⟨p, hp, rfl⟩ j hj
  simp [apply, inclLinear, hN p hp j hj, not_lt.2 hj]

/-- The image of a fibrewise submanifold in the first coordinates is one. -/
theorem isFibrewiseSubmanifold_image {d : ℕ} (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold d (inclPoint N ⁻¹' M)) :
    IsFibrewiseSubmanifold d (inclPoint N ⁻¹' (F.apply '' M)) := by
  have : Nonempty (TopologicalSimplex a.len) := ⟨stdSimplex.vertex 0⟩
  have hs : IsSmoothAlongFibres F.chartMap univ := F.isSmoothAlongFibres_chartMap
  obtain ⟨G, hGs, -, hG, hG'⟩ := F.exists_chartHomeo
  rw [F.inclPoint_preimage_image hN, ← funext hG]
  exact hfam.image_openPartialHomeomorph G (hGs ▸ subset_univ _) (fun q _ => by rw [hG])
    ((hs.mono (subset_univ _)).congr G.open_source fun q _ => by rw [hG]) hG'

/-- The derivative of the move carries tangent spaces to those of the image. -/
theorem map_verticalTangent (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold n (inclPoint N ⁻¹' M)) {p : Point n a.len} (hp : p ∈ M) :
    (verticalTangent M p).map (F.tangentMap p).toLinearMap =
      verticalTangent (F.apply '' M) (F.apply p) := by
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
  rw [F.apply_inclPoint, verticalTangent_inclPoint hN, verticalTangent_inclPoint (F.zero_image hN),
    ← Submodule.map_comp]
  set A : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ _ + fibreDeriv F.change q with hA
  set T := Submodule.span ℝ (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' M} q.1)
  have hcomp : (F.tangentMap (inclPoint N q)).toLinearMap.comp (inclLinear n N).toLinearMap =
      (inclLinear n N).toLinearMap.comp A.toLinearMap :=
    LinearMap.ext fun v => F.tangentMap_inclLinear q v
  rw [hcomp, Submodule.map_comp]
  congr 1
  have hm : (F.chartMap q, q.2) ∈ inclPoint N ⁻¹' (F.apply '' M) := by
    rw [F.inclPoint_preimage_image hN]
    exact ⟨q, hp, rfl⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    refine tangentConeAt_mono ?_
      ((F.hasFDerivAt_chartMap q).hasFDerivWithinAt.mapsTo_tangent_cone hv)
    rintro _ ⟨e, he, rfl⟩
    exact (F.inclPoint_preimage_image hN).symm ▸ ⟨(e, q.2), he, rfl⟩
  · rw [← (Submodule.equivMapOfInjective A.toLinearMap (F.injective_fibreDeriv q)
        T).finrank_eq, hfam.finrank_span_tangentConeAt (p := q) hp]
    exact ((F.isFibrewiseSubmanifold_image hN hfam).finrank_span_tangentConeAt hm).symm

end Image

/-- A move fits a family when it changes times only within a compact part of the box and the moved
parts still project submersively over the intervals. -/
structure Fits (F : Move n N (TopologicalSimplex a.len))
    (σ : BordismFamily n m k a.len) : Prop where
  exists_support : ∃ K, IsCompact K ∧ K ⊆ σ.intervals.box ∧ F.KeepsTimes σ.total K
  submersive : ∀ β, ∀ p ∈ σ.part β, ∀ i, ∀ j,
    (F.apply p).1.2 i ∈ Icc ((σ.intervals i).lo j p.2) ((σ.intervals i).hi j p.2) →
      SurjectsOntoTimesFrom ((verticalTangent (σ.part β) p).map (F.tangentMap p).toLinearMap) i
  chart : IsChartBound σ N

/-- A fitting move of a pullback. -/
theorem Fits.pull {F : Move n N (TopologicalSimplex b.len)} {σ : BordismFamily n m k b.len}
    (h : F.Fits σ)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    (F.pull u).Fits (pullFamily u σ) where
  exists_support := by
    obtain ⟨K, hK, hKbox, hs⟩ := h.exists_support
    refine ⟨((Prod.fst '' K) ×ˢ univ) ∩ Prod.map id u ⁻¹' K,
      ((hK.image continuous_fst).prod isCompact_univ).inter_right
        (hK.isClosed.preimage (continuous_id.prodMap u.continuous)),
      fun q hq i => hKbox hq.2 i, fun q hq => ?_⟩
    have hmem : (q.1, u q.2) ∈ σ.total := (DimensionOne.pullPoint u σ ⟨q, hq⟩).2
    exact (hs (q.1, u q.2) hmem).imp id fun h' =>
      ⟨⟨⟨⟨_, h'.1, rfl⟩, trivial⟩, h'.1⟩, ⟨⟨⟨_, h'.2, rfl⟩, trivial⟩, h'.2⟩⟩
  submersive β p hp i j hj := h.submersive β (p.1, u p.2) hp i j hj
  chart := h.chart.pull u

variable {σ : BordismFamily n m k a.len} {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ)

include h in
/-- A moved part of a family is a family of bordisms over the same intervals. -/
theorem Fits.isBordismFamily_image (β : Fin m) :
    IsBordismFamily σ.intervals (F.apply '' σ.part β) where
  mem_box := by
    obtain ⟨K, hK, hKbox, hs⟩ := h.exists_support
    rintro _ ⟨p, hp, rfl⟩
    exact (hs.timeParam_apply_mem_iff F hK.isClosed hKbox
      (subset_closure (mem_iUnion.2 ⟨β, hp⟩))).2 ((σ.isBordismFamily β).mem_box p hp)
  exists_chart := ⟨N, F.zero_image fun p hp => h.chart.zero p (mem_iUnion.2 ⟨β, hp⟩),
    F.isFibrewiseSubmanifold_image (fun p hp => h.chart.zero p (mem_iUnion.2 ⟨β, hp⟩))
      (h.chart.part β)⟩
  isClosed p hp hbox := by
    obtain ⟨K, hK, hKbox, hs⟩ := h.exists_support
    rw [show F.apply = F.homeo from rfl, ← F.homeo.image_closure] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hq' : q ∈ closure σ.total := closure_mono (subset_iUnion σ.part β) hq
    exact ⟨q, (σ.isBordismFamily β).isClosed q hq
      ((hs.timeParam_apply_mem_iff F hK.isClosed hKbox hq').1 hbox), rfl⟩
  proper L hL hLbox := by
    obtain ⟨K, hK, hKbox, hs⟩ := h.exists_support
    have hc := (σ.isBordismFamily β).proper _ (hL.union hK) (union_subset hLbox hKbox)
    have heq : F.apply '' σ.part β ∩ timeParam ⁻¹' L =
        F.homeo '' (σ.part β ∩ timeParam ⁻¹' (L ∪ K) ∩ F.homeo ⁻¹' (timeParam ⁻¹' L)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨p, hp, rfl⟩, hpL⟩
        exact ⟨p, ⟨⟨hp, (hs.timeParam_apply_mem_iff F hK.isClosed subset_union_right
          (subset_closure (mem_iUnion.2 ⟨β, hp⟩))).1 (Or.inl hpL)⟩, hpL⟩, rfl⟩
      · rintro _ ⟨p, ⟨⟨hp, -⟩, hpL⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hpL⟩
    rw [heq]
    exact (hc.inter_right ((hL.isClosed.preimage continuous_timeParam).preimage
      F.homeo.continuous)).image F.homeo.continuous
  bounded := by
    obtain ⟨C, hC⟩ := F.bounded
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j => ?_
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
      (Bornology.forall_isBounded_image_eval_iff.2 (σ.isBordismFamily β).bounded j)
    refine isBounded_iff_forall_norm_le.2 ⟨R + |C|, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    have h1 := hR _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    simp only [Function.eval] at h1 ⊢
    change ‖p.1.1 j + (inclLinear n N (F.change (projLinear n N p.1, p.2))).1 j‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    by_cases hj : j < N
    · have h2 := (norm_le_pi_norm (F.change (projLinear n N p.1, p.2)).1 ⟨j, hj⟩).trans
        ((norm_fst_le _).trans ((hC _).trans (le_abs_self C)))
      simpa [inclLinear, hj] using h2
    · simp [inclLinear, hj]
  submersive := by
    rintro _ ⟨p, hp, rfl⟩ i j hj
    rw [← F.map_verticalTangent (fun q hq => h.chart.zero q (mem_iUnion.2 ⟨β, hq⟩))
      (h.chart.part β) hp]
    exact h.submersive β p hp i j hj

/-- The moved family. -/
def Fits.moveFamily : BordismFamily n m k a.len where
  intervals := σ.intervals
  part β := F.apply '' σ.part β
  isBordismFamily := h.isBordismFamily_image
  disjoint _ _ hne := disjoint_image_of_injective F.homeo.injective (σ.disjoint hne)

/-- The points of a moved family are the moved points. -/
theorem Fits.total_moveFamily : h.moveFamily.total = F.apply '' σ.total :=
  (image_iUnion ..).symm

/-- Membership in a moved family. -/
theorem Fits.mem_total_moveFamily (p : Point n a.len) :
    p ∈ h.moveFamily.total ↔ F.homeo.symm p ∈ σ.total := by
  rw [h.total_moveFamily]
  exact ⟨fun ⟨q, hq, hqp⟩ => by rwa [← hqp, show F.apply q = F.homeo q from rfl,
      F.homeo.symm_apply_apply],
    fun hp => ⟨_, hp, F.homeo.apply_symm_apply p⟩⟩

/-- The point of the family under a point of the moved one. -/
def Fits.oldPoint (p : h.moveFamily.total) : σ.total :=
  ⟨F.homeo.symm p.1, (h.mem_total_moveFamily p.1).1 p.2⟩

/-- The moved field: the values are moved by the derivative. -/
def Fits.moveTangentField (φ : TangentField D σ.total) : TangentField D h.moveFamily.total where
  value p := D.map (F.tangentMap (h.oldPoint p).1).toLinearMap (φ.value (h.oldPoint p))
  continuous_value := by
    have hc : Continuous h.oldPoint :=
      (F.homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _
    exact D.continuous_map
      (F.continuous_tangentMap (continuous_subtype_val.comp (hc.comp continuous_fst))
        continuous_snd)
      (φ.continuous_value.comp hc)
  isAdmissible p := by
    have h' := D.isAdmissible_map (φ.isAdmissible (h.oldPoint p))
      (L := (F.tangentMap (h.oldPoint p).1).toLinearMap)
      ((F.tangentMap_injective (h.oldPoint p).1).injOn)
    rw [F.map_verticalTangent h.chart.zero h.chart.total (h.oldPoint p).2,
      show F.apply (h.oldPoint p).1 = p.1 from F.homeo.apply_symm_apply p.1] at h'
    exact (congrArg (fun T => verticalTangent T p.1) h.total_moveFamily).symm ▸ h'

/-- The moved family with its field. -/
def moveField (σ : StructuredFamily (fieldStructure D) m k a)
    {F : Move n N (TopologicalSimplex a.len)}
    (h : F.Fits σ.1) : StructuredFamily (fieldStructure D) m k a :=
  ⟨h.moveFamily, h.moveTangentField σ.2⟩

end Move

/-- A pullback of a moved family is the moved pullback. -/
theorem pullField_moveField (σ : StructuredFamily (fieldStructure D) m k b)
    {F : Move n N (TopologicalSimplex b.len)}
    (h : F.Fits σ.1) (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    pullField u (Move.moveField σ h) = Move.moveField (pullField u σ) (h.pull u) := by
  have key : ∀ p : Point n a.len,
      F.homeo.symm (p.1, u p.2) = (((F.pull u).homeo.symm p).1, u p.2) := fun p => by
    apply F.homeo.injective
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext ?_ rfl
    exact (congrArg Prod.fst ((F.pull u).homeo.apply_symm_apply p)).symm
  have hfam : pullFamily u (Move.moveField σ h).1 =
      (Move.moveField (pullField u σ) (h.pull u)).1 := by
    refine BordismFamily.ext rfl (funext fun β => Set.ext fun p => ?_)
    have hl : Prod.map id u p ∈ F.homeo '' σ.1.part β ↔
        F.homeo.symm (p.1, u p.2) ∈ σ.1.part β := by
      rw [Homeomorph.image_eq_preimage_symm]; rfl
    have hr : p ∈ (F.pull u).homeo '' (Prod.map id u ⁻¹' σ.1.part β) ↔
        (((F.pull u).homeo.symm p).1, u p.2) ∈ σ.1.part β := by
      rw [Homeomorph.image_eq_preimage_symm]; rfl
    exact hl.trans (by rw [key]; exact hr.symm)
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' => ?_
  have e : pullPoint u σ.1 ((h.pull u).oldPoint ⟨p, hp'⟩) =
      h.oldPoint (pullPoint u (Move.moveField σ h).1 ⟨p, hp⟩) :=
    Subtype.ext (key p).symm
  have e1 : (((F.pull u).homeo.symm p).1, u p.2) = F.homeo.symm (p.1, u p.2) := (key p).symm
  change D.map
      (F.tangentMap (h.oldPoint (pullPoint u (Move.moveField σ h).1 ⟨p, hp⟩)).1).toLinearMap
      (TangentField.value σ.2 (h.oldPoint (pullPoint u (Move.moveField σ h).1 ⟨p, hp⟩))) =
    D.map ((F.pull u).tangentMap ((h.pull u).oldPoint ⟨p, hp'⟩).1).toLinearMap
      (TangentField.value σ.2 (pullPoint u σ.1 ((h.pull u).oldPoint ⟨p, hp'⟩)))
  rw [e, ← Subtype.ext_iff.1 e]
  rfl

/-- A move without change does nothing. -/
theorem moveField_eq_self (σ : StructuredFamily (fieldStructure D) m k a)
    {F : Move n N (TopologicalSimplex a.len)}
    (h : F.Fits σ.1) (hF : ∀ q, F.change q = 0) : Move.moveField σ h = σ := by
  have happ : ∀ p, F.apply p = p := fun p => Prod.ext (by simp [Move.apply, hF]) rfl
  have hfam : (Move.moveField σ h).1 = σ.1 := BordismFamily.ext rfl (funext fun β => by
    show F.apply '' σ.1.part β = σ.1.part β
    rw [funext happ, image_id'])
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' => ?_
  have hold : h.oldPoint ⟨p, hp⟩ = ⟨p, hp'⟩ :=
    Subtype.ext (F.homeo.symm_apply_eq.2 (happ p).symm)
  change D.map (F.tangentMap (h.oldPoint ⟨p, hp⟩).1).toLinearMap
    (TangentField.value σ.2 (h.oldPoint ⟨p, hp⟩)) = _
  rw [hold]
  have hz : ∀ q, fibreDeriv F.change q = 0 := fun q => by
    rw [fibreDeriv, show (fun e => F.change (e, q.2)) = fun _ => 0 from funext fun e => hF _]
    exact fderiv_const_apply 0
  have hid : (F.tangentMap p).toLinearMap = LinearMap.id := by
    ext v <;> simp [Move.tangentMap, hz]
  rw [hid, D.map_id]

end CobordismLow.Generic
