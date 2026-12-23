/-
Maps that factor through the models of several gaps factor through their common part.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapMaps
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedFusionLift

/-!
# The common parts of the gap models

A point below the gap `n` and above the gap `m < n` is in the ring between them.  So a family of
connected members that maps through the models of two gaps maps through their overlap, and one
that maps through the models of three maps through their common part.

* `FactorizationHomology.Bridge.mem_ringMu_of_mem`: points on both sides of two gaps.
* `exists_gapFactor_two`, `exists_gapFactor_three`: the factorisations.
* `isEmbedding_gapIncl`, `isEmbedding_gapOverlap`: composition with the models and with their
  overlaps embeds morphisms.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The radial move by a map takes some point to a given one when the depth of that is a value. -/
theorem exists_radialScale_eq {a : IncreasingMap} {z : ℂ} (hz : z ≠ 0)
    (h : -Real.log ‖z‖ ∈ range (a : ℝ → ℝ)) : ∃ w : ℂ, w ≠ 0 ∧ radialScale a w = z := by
  obtain ⟨x, hx⟩ := h
  refine ⟨Real.exp (a x - x) • z, smul_ne_zero (Real.exp_ne_zero _) hz, ?_⟩
  have hd : -Real.log ‖Real.exp (a x - x) • z‖ = x := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hz), Real.log_exp]
    linarith
  rw [radialScale, smul_smul, ← Real.exp_add, hd, show Real.log ‖Real.exp (a x - x) • z‖ = -x by
    linarith, show -(a x + -x) + (a x - x) = 0 by ring, Real.exp_zero, one_smul]

/-- A point of the pushed surface and of the shrunk marked plane is in a ring of the depths they
have in common. -/
theorem mem_ringMu_of_mem {β b a : IncreasingMap} (hβ : β.FixesNonpos) (hb : ExtendsToOrigin b)
    (h : range (β : ℝ → ℝ) ∩ range (b : ℝ → ℝ) ⊆ range (a : ℝ → ℝ)) {q : S}
    (h₁ : q ∈ range (MarkedPointSurface.forget.map (muOuter hr (RadialDepth.ofRadial β hβ))))
    (h₂ : q ∈ range (MarkedPointSurface.forget.map
      (muInner e (planeRadial.{u} b hb) (toContinuousMap_planeRadial_zero hb)))) :
    q ∈ range (MarkedPointSurface.forget.map (ringMu e a)) := by
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨p, hp⟩ := h₂
  set p' := Hom.toContinuousMap (planeRadial b hb) p
  have hq : Hom.toContinuousMap e p' = q :=
    (forget_map_comp_apply (planeRadial b hb) e p).symm.trans hp
  obtain ⟨z, hz, hz'⟩ := exists_eq_map_of_radialPush hr (RadialDepth.ofRadial β hβ) (q := s)
    ((forget_map_comp_apply _ j s).symm.trans (hs.trans hq.symm))
  set c := planeCoords.symm (ModelDisk.toPlane p')
  have hc0 : c ≠ 0 := hz' ▸ RadialDepth.map_ne_zero _ hz
  have hcb : radialScale b (planeCoords.symm (ModelDisk.toPlane p)) = c :=
    (congrFun (planeComplexMap_planeRadial.{u} hb) _).symm.trans (planeComplexMap_apply_coord _ p)
  have hw : planeCoords.symm (ModelDisk.toPlane p) ≠ 0 := fun e0 =>
    hc0 (hcb.symm.trans ((congrArg _ e0).trans (radialScale_zero b)))
  obtain ⟨w, hw0, hwc⟩ := exists_radialScale_eq (a := a) hc0 (h ⟨⟨-Real.log ‖z‖, by
      rw [hz', RadialDepth.norm_map _ hz, Real.log_exp, neg_neg]
      rfl⟩,
    ⟨-Real.log ‖planeCoords.symm (ModelDisk.toPlane p)‖, by rw [← hcb, depth_radialScale b hw]⟩⟩)
  refine ⟨puncturedPoint w hw0, ((forget_map_comp_apply _ e _).trans (congrArg _ ?_)).trans hq⟩
  refine (forget_map_comp_apply _ puncturedIncl _).trans ?_
  refine (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane
    (planeCoords.symm.injective ?_)).trans (ModelDisk.ofPlane_toPlane _))
  exact (puncturedCoord_radialPunctured a _).trans
    ((congrArg (radialScale a) (puncturedCoord_puncturedPoint w hw0)).trans hwc)

/-- A point below the gap `n` and above the gap `m` is between them. -/
theorem mem_ringMu_gap {m n : ℕ} (h : m < n) {q : S}
    (h₁ : q ∈ range (MarkedPointSurface.forget.map
      (muOuter hr (RadialDepth.ofRadial (outerAt n) (fixesNonpos_outerAt n)))))
    (h₂ : q ∈ range (MarkedPointSurface.forget.map (muInner e
      (planeRadial.{u} (innerAt m) (extendsToOrigin_innerAt m))
        (toContinuousMap_planeRadial_zero _)))) :
    q ∈ range (MarkedPointSurface.forget.map (ringMu e (ringAt m n h))) :=
  mem_ringMu_of_mem hr _ _ (by
    rw [range_outerAt, range_innerAt, range_ringAt, Iio_inter_Ioi]) h₁ h₂

/-! ### Points of a map through a model -/

theorem exists_index_pairMu (β b : IncreasingMap) (hβ hb h) (a : Fin 2) :
    ∃ j, Fam.Hom.index (pairMu hr β b hβ hb h).1 a = some j :=
  ⟨(0 : Fin 1), by fin_cases a <;> rfl⟩

theorem exists_index_layersMu (β a b : IncreasingMap) (hβ hb h₁ h₂) (i : Fin 3) :
    ∃ j, Fam.Hom.index (layersMu hr β a b hβ hb h₁ h₂).1 i = some j :=
  ⟨(0 : Fin 1), by fin_cases i <;> rfl⟩

variable {D : coveringClass.{u}.Wide} {f : D ⟶ markedOne (ofChart e)} {i : Fin D.fam.1}
  {l : Fin 1}

/-- The points of a map through a model are on one side of its gap. -/
theorem mem_or_mem_of_gap {n : ℕ} {d : D ⟶ markedPair (unmarked S') markedPlane}
    (w : d ≫ gapIncl hr n = f) (h : Fam.Hom.index f.1 i = some l) (x : (D.fam.2 i).surface) :
    MarkedPointSurface.forget.map (slot f.1 h) x ∈ range (MarkedPointSurface.forget.map
        (muOuter hr (RadialDepth.ofRadial (outerAt n) (fixesNonpos_outerAt n)))) ∨
      MarkedPointSurface.forget.map (slot f.1 h) x ∈ range (MarkedPointSurface.forget.map (muInner e
        (planeRadial.{u} (innerAt n) (extendsToOrigin_innerAt n))
          (toContinuousMap_planeRadial_zero _))) := by
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨a, ha, hx⟩ := exists_mem_range_of_comp (congrArg Subtype.val w) h x
  fin_cases a
  · exact Or.inl (by rwa [slot_eq (gapIncl hr n).1 ha
      (f := muOuter hr (RadialDepth.ofRadial (outerAt n) (fixesNonpos_outerAt n))) rfl] at hx)
  · exact Or.inr (by rwa [slot_eq (gapIncl hr n).1 ha (f := muInner e
      (planeRadial.{u} (innerAt n) (extendsToOrigin_innerAt n))
        (toContinuousMap_planeRadial_zero _)) rfl] at hx)

variable (hD : ∀ i, ConnectedSpace (D.fam.2 i).surface)

include hD in
/-- **A map through two models is a map through their overlap.** -/
theorem exists_gapFactor_two {m n : ℕ} (h : m < n) {f : D ⟶ markedOne (ofChart e)}
    {a b : D ⟶ markedPair (unmarked S') markedPlane} (ha : a ≫ gapIncl hr m = f)
    (hb : b ≫ gapIncl hr n = f) : ∃ c, c ≫ gapFst S' h ≫ gapIncl hr m = f := by
  rw [gapFst_incl hr h]
  refine exists_wide_comp_eq _ f (exists_index_layersMu hr _ _ _ _ _ _ _) fun i l hl => ?_
  have := hD i
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine exists_range_subset_of_forall_mem f.1 hl _ fun x => ?_
  have key : ∀ (t : Fin 3) (ht : Fam.Hom.index (layersMu hr (outerAt m) (ringAt m n h) (innerAt n)
      (fixesNonpos_outerAt m) (extendsToOrigin_innerAt n) (outerAt_lt_ringAt h)
      (ringAt_lt_innerAt h)).1 t = some (0 : Fin 1)) (g : _) (_ : slot _ ht = g),
      MarkedPointSurface.forget.map (slot f.1 hl) x ∈ range (MarkedPointSurface.forget.map g) →
        ∃ (a : Fin 3) (ha : Fam.Hom.index (layersMu hr (outerAt m) (ringAt m n h) (innerAt n)
          (fixesNonpos_outerAt m) (extendsToOrigin_innerAt n) (outerAt_lt_ringAt h)
          (ringAt_lt_innerAt h)).1 a = some (0 : Fin 1)),
          MarkedPointSurface.forget.map (slot f.1 hl) x ∈
            range (MarkedPointSurface.forget.map (slot _ ha)) :=
    fun t ht g hg hx => ⟨t, ht, hg ▸ hx⟩
  rcases mem_or_mem_of_gap hr ha hl x with h₁ | h₁
  · exact key (0 : Fin 3) rfl _ (slot_eq _ _ rfl) h₁
  rcases mem_or_mem_of_gap hr hb hl x with h₂ | h₂
  · exact key (1 : Fin 3) rfl _ (slot_eq _ _ rfl) (mem_ringMu_gap hr h h₂ h₁)
  · exact key (2 : Fin 3) rfl _ (slot_eq _ _ rfl) h₂

theorem oneInr_congr {X : coveringClass.{u}.Wide} {M : MarkedPointSurface.{u}} {t : Fin X.fam.1}
    {f g : X.fam.2 t ⟶ M} (h : f = g) :
    (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component X.fam (markedOne M).fam t) =
      Sum.inr ⟨(0 : Fin 1), g⟩ :=
  congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component X.fam (markedOne M).fam t)) h

/-- The gluing of the inner two of four layers, in the first of three models. -/
theorem gapQuadFirst_incl_component {i l k : ℕ} (h : i < l) (h' : l < k) :
    ((gapQuadFirst h' S' ≫ gapFst S' h) ≫ gapIncl hr i).1.1 =
      fun t : Fin 4 => Sum.inr ⟨(0 : Fin 1),
        match t with
        | 0 => muOuter hr (RadialDepth.ofRadial (outerAt i) (fixesNonpos_outerAt i))
        | 1 => ringMu e (ringAt i l h)
        | 2 => ringMu e (ringAt l k h')
        | 3 => muInner e (planeRadial.{u} (innerAt k) (extendsToOrigin_innerAt k))
            (toContinuousMap_planeRadial_zero _)⟩ := by
  rw [gapQuadFirst, gapFst, quadFirstAt_gapBesideLeft]
  funext t
  fin_cases t
  · exact oneInr_congr (Category.id_comp _)
  · exact oneInr_congr
      ((ringIn_muInner _ _ _).trans (congrArg _ (ringInStep_comp h)))
  · refine oneInr_congr
      ((ringIn_muInner _ _ _).trans (congrArg _ ?_))
    rw [IncreasingMap.comp_assoc, innerStep_comp, ringInStep_comp]
  · refine oneInr_congr ((markedEnd_muInner _ _).trans
      (Subtype.ext ?_))
    have e' : ((innerStep h').comp (innerStep h)).comp (innerAt i) = innerAt k := by
      rw [IncreasingMap.comp_assoc, innerStep_comp, innerStep_comp]
    exact congrArg (· ≫ e) (planeComplexMap_injective (by
      rw [planeComplexMap_planeRadial, planeComplexMap_planeRadial, e']))

include hD in
/-- **A map through three models is a map through their common part.** -/
theorem exists_gapFactor_three {i l k : ℕ} (h : i < l) (h' : l < k)
    {f : D ⟶ markedOne (ofChart e)} (hi : ∃ d, d ≫ gapIncl hr i = f)
    (hl : ∃ d, d ≫ gapIncl hr l = f) (hk : ∃ d, d ≫ gapIncl hr k = f) :
    ∃ d, d ≫ gapQuadFirst h' S' ≫ gapFst S' h ≫ gapIncl hr i = f := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hl
  obtain ⟨c, hc⟩ := hk
  rw [← Category.assoc (gapQuadFirst h' S')]
  have hcomp := gapQuadFirst_incl_component hr h h'
  refine exists_wide_comp_eq _ f (fun t => ⟨(0 : Fin 1), Fam.Hom.index_of_eq_inr _
    (congrFun hcomp t)⟩) fun t u hu => ?_
  have := hD t
  obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine exists_range_subset_of_forall_mem f.1 hu _ fun x => ?_
  have key : ∀ (s : Fin 4) (g : _), ((gapQuadFirst h' S' ≫ gapFst S' h) ≫ gapIncl hr i).1.1 s =
      Sum.inr ⟨(0 : Fin 1), g⟩ → MarkedPointSurface.forget.map (slot f.1 hu) x ∈
        range (MarkedPointSurface.forget.map g) →
        ∃ (a : Fin 4) (ha : Fam.Hom.index
          ((gapQuadFirst h' S' ≫ gapFst S' h) ≫ gapIncl hr i).1 a = some (0 : Fin 1)),
          MarkedPointSurface.forget.map (slot f.1 hu) x ∈
            range (MarkedPointSurface.forget.map (slot _ ha)) := fun s g hg hx =>
    ⟨s, Fam.Hom.index_of_eq_inr _ hg, by rwa [slot_eq _ (Fam.Hom.index_of_eq_inr _ hg) hg]⟩
  rcases mem_or_mem_of_gap hr ha hu x with h₁ | h₁
  · exact key (0 : Fin 4) _ (congrFun hcomp (0 : Fin 4)) h₁
  rcases mem_or_mem_of_gap hr hb hu x with h₂ | h₂
  · exact key (1 : Fin 4) _ (congrFun hcomp (1 : Fin 4)) (mem_ringMu_gap hr h h₂ h₁)
  rcases mem_or_mem_of_gap hr hc hu x with h₃ | h₃
  · exact key (2 : Fin 4) _ (congrFun hcomp (2 : Fin 4)) (mem_ringMu_gap hr h' h₃ h₂)
  · exact key (3 : Fin 4) _ (congrFun hcomp (3 : Fin 4)) h₃

include hD in
/-- Composition with a model embeds morphisms. -/
theorem isEmbedding_gapIncl (n : ℕ) :
    IsEmbedding fun a : D ⟶ markedPair (unmarked S') markedPlane => a ≫ gapIncl hr n :=
  isEmbedding_wide_postcomp _ (exists_index_pairMu hr _ _ _ _ _) fun i => (hD i).toNonempty

include hD in
/-- Composition with an overlap embeds morphisms. -/
theorem isEmbedding_gapOverlap {m n : ℕ} (h : m < n) :
    IsEmbedding fun a : D ⟶ markedTriple (unmarked S') (unmarked puncturedPlane) markedPlane =>
      a ≫ gapFst S' h ≫ gapIncl hr m := by
  rw [gapFst_incl hr h]
  exact isEmbedding_wide_postcomp _ (exists_index_layersMu hr _ _ _ _ _ _ _) fun i =>
    (hD i).toNonempty

end FactorizationHomology.Bridge

end
