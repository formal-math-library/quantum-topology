/-
The parts of a disjoint union of curves, and its hits with a chain.
-/
import Canon.Lemmas.BareCurves.CurveSigns
import Canon.Lemmas.BareCurves.HitChains
import Canon.Lemmas.BareCurves.SkewHits
import Canon.Lemmas.BareCurves.Value.AddedCurve
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink

/-!
# The parts of a disjoint union of curves

## Main results

* `BareCurves.IsClean.of_sum`, `BareCurves.IsEdgeHolomorphic.of_sum`,
  `BareCurves.mem_reduced_of_sum`, `BareCurves.ChainSystem.IsSkew.of_sum`: properties of a disjoint
  union that its parts have.
* `BareCurves.boundaryPoints_sum`: the framed points of its boundary.
* `BareCurves.ChainSystem.hits_sum`: the hits with a chain add up.
* `BareCurves.ChainSystem.hits_eq_of_notMem`: the hits with a chain do not depend on its direction
  if the curve does not meet the boundary of the chain.
-/

open Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

theorem IsClean.of_sum {L : Set X} {u v : BareMap L} (h : IsClean E (u.sum v)) :
    IsClean E u ∧ IsClean E v := by
  refine ⟨⟨h.1.comp ContMDiff.inl, h.2.1.comp Sum.inl_injective, fun p => ?_, fun p hp => ?_⟩,
    ⟨h.1.comp ContMDiff.inr, h.2.1.comp Sum.inr_injective, fun p => ?_, fun p hp => ?_⟩⟩
  · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Function.Injective A)
      (mfderiv_sum_inl p)).mp (h.2.2.1 (.inl p))
  · exact h.2.2.2 (.inl p) (inl_mem_interior_sum.2 hp)
  · exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Function.Injective A)
      (mfderiv_sum_inr p)).mp (h.2.2.1 (.inr p))
  · exact h.2.2.2 (.inr p) (inr_mem_interior_sum.2 hp)

theorem IsEdgeHolomorphic.of_sum {L : Set X} {u v : BareMap L} {J : EndoField E X}
    (h : IsEdgeHolomorphic J (u.sum v).toFun) :
    IsEdgeHolomorphic J u.toFun ∧ IsEdgeHolomorphic J v.toFun := by
  refine ⟨⟨h.1.comp ContMDiff.inl, fun p hp => ?_⟩, ⟨h.1.comp ContMDiff.inr, fun p hp => ?_⟩⟩
  · have h1 := h.2 (.inl p) (inl_mem_boundary_iff.2 hp)
    rw [mfderiv_sum_inl] at h1
    exact h1
  · have h1 := h.2 (.inr p) (inr_mem_boundary_iff.2 hp)
    rw [mfderiv_sum_inr] at h1
    exact h1

theorem mem_reduced_of_sum {L : Set X} {u v : BareMap L} (h : u.sum v ∈ BareMap.reduced L) :
    u ∈ BareMap.reduced L ∧ v ∈ BareMap.reduced L := by
  refine ⟨fun p => ?_, fun p => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := h (.inl p)
    obtain ⟨r, hr, rfl⟩ := (image_component_of_isClosedEmbedding .inl isOpenMap_inl p).superset hq
    exact ⟨r, hr, inl_mem_boundary_iff.1 hq'⟩
  · obtain ⟨q, hq, hq'⟩ := h (.inr p)
    obtain ⟨r, hr, rfl⟩ := (image_component_of_isClosedEmbedding .inr isOpenMap_inr p).superset hq
    exact ⟨r, hr, inr_mem_boundary_iff.1 hq'⟩

/-- The framed points of the boundary of a disjoint union. -/
theorem boundaryPoints_sum {L : Set X} {F : Set ℂ} (i : thickening F → X)
    (V : ∀ m : thickening F, TangentSpace (𝓡 3) m) (u v : BareMap L) :
    boundaryPoints (E := E) i V (u.sum v).toFun =
      boundaryPoints (E := E) i V u.toFun ∪ boundaryPoints (E := E) i V v.toFun := by
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro q ⟨p | p, hp, m, w, a, e, b, hm, ha, he, hw, hq⟩
    · rw [mfderiv_sum_inl] at hw
      exact .inl ⟨p, inl_mem_boundary_iff.1 hp, m, w, a, e, b, hm, ha, he, hw, hq⟩
    · rw [mfderiv_sum_inr] at hw
      exact .inr ⟨p, inr_mem_boundary_iff.1 hp, m, w, a, e, b, hm, ha, he, hw, hq⟩
  · rintro q ⟨p, hp, m, w, a, e, b, hm, ha, he, hw, hq⟩
    rw [← mfderiv_sum_inl (v := v)] at hw
    exact ⟨.inl p, inl_mem_boundary_iff.2 hp, m, w, a, e, b, hm, ha, he, hw, hq⟩
  · rintro q ⟨p, hp, m, w, a, e, b, hm, ha, he, hw, hq⟩
    rw [← mfderiv_sum_inr (u := u)] at hw
    exact ⟨.inr p, inr_mem_boundary_iff.2 hp, m, w, a, e, b, hm, ha, he, hw, hq⟩

variable {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : thickening F → X} (C : ChainSystem part J i) {u v : BareMap (range i)} {t : ℝ} {η : R3}

variable {C} in
theorem ChainSystem.IsSkew.of_sum {q : ℝ × R3} (h : C.IsSkew q (u.sum v)) :
    C.IsSkew q u ∧ C.IsSkew q v := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨m, hm, h1⟩ := h (.inl p) (inl_mem_boundary_iff.2 hp)
    rw [mfderiv_sum_inl] at h1
    exact ⟨m, hm, h1⟩
  · obtain ⟨m, hm, h1⟩ := h (.inr p) (inr_mem_boundary_iff.2 hp)
    rw [mfderiv_sum_inr] at h1
    exact ⟨m, hm, h1⟩

variable (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)

include hi in
/-- The hits of a disjoint union with a chain add up. -/
theorem ChainSystem.hits_sum (hu : IsClean E (u.sum v))
    (hu' : IsEdgeHolomorphic (J t) (u.sum v).toFun) (hη : η ∈ ball 0 1)
    (h : C.IsSkew (t, η) (u.sum v)) (k : ι) :
    C.hits k (t, η) (u.sum v) univ = C.hits k (t, η) u univ + C.hits k (t, η) v univ := by
  have hg : Continuous (C.toFun k (t, η)) := (C.isWall k t η hη).contMDiff.continuous
  have hr := C.contMDiff_room.continuous
  let A : Set (u.carrier ⊕ v.carrier) := Sum.inl '' univ
  let B : Set (u.carrier ⊕ v.carrier) := Sum.inr '' univ
  have hA : A = range Sum.inl := image_univ
  have hB : B = range Sum.inr := image_univ
  have hAB : A ∪ B = univ := by rw [hA, hB, range_inl_union_range_inr]
  have hd : Disjoint A B := by rw [hA, hB]; exact isCompl_range_inl_range_inr.disjoint
  have h1 := C.hasHits hi hu' hu hη h k (K := A) (hA ▸ ⟨isClosed_range_inl, isOpen_range_inl⟩)
  have h2 := C.hasHits hi hu' hu hη h k (K := B) (hB ▸ ⟨isClosed_range_inr, isOpen_range_inr⟩)
  have h3 := HasHits.add (S := (u.sum v).carrier) hd h1 h2
  have h4 := (hasHits_image_iff (S := u.carrier) (S' := u.carrier ⊕ v.carrier) isOpen_univ
    ContMDiff.inl.contMDiffOn Sum.inl_injective.injOn
    (fun p _ => orientation_sum (S := u.carrier) (T := v.carrier) ▸
      Manifold.Orientation.preserves_inl _ _ p) fun p _ => inl_mem_boundary_iff).1 h1
  have h5 := (hasHits_image_iff (S := v.carrier) (S' := u.carrier ⊕ v.carrier) isOpen_univ
    ContMDiff.inr.contMDiffOn Sum.inr_injective.injOn
    (fun p _ => orientation_sum (S := u.carrier) (T := v.carrier) ▸
      Manifold.Orientation.preserves_inr _ _ p) fun p _ => inr_mem_boundary_iff).1 h2
  exact (congrArg (C.hits k (t, η) (u.sum v)) hAB.symm).trans
    ((h3.hitNumber_eq (hAB ▸ isOpen_univ) (hr.comp (u.sum v).continuous_toFun).continuousOn
      hg).trans (congrArg₂ _
        (h4.hitNumber_eq isOpen_univ (hr.comp u.continuous_toFun).continuousOn hg).symm
        (h5.hitNumber_eq isOpen_univ (hr.comp v.continuous_toFun).continuousOn hg).symm))

/-- The hits with a chain do not depend on its direction if the curve does not meet the part of the
threefold that bounds the chain. -/
theorem ChainSystem.hits_eq_of_notMem {k : ι}
    (hk : ∀ p, ∀ m : thickening F, part m = k → u.toFun p ≠ i m) (t : ℝ) {η η' : R3}
    (hη : η ∈ ball 0 1) (hη' : η' ∈ ball 0 1) :
    C.hits k (t, η) u univ = C.hits k (t, η') u univ := by
  have key {η η' : R3} (hη : η ∈ ball 0 1) (hη' : η' ∈ ball 0 1) {n : ℤ}
      (h : HasHits (C.orientation k) univ (C.room ∘ u.toFun) (C.toFun k (t, η)) n) :
      HasHits (C.orientation k) univ (C.room ∘ u.toFun) (C.toFun k (t, η')) n := by
    let ζ (s : ℝ) : R3 := AffineMap.lineMap η η' (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
    have hζ (s : ℝ) : ζ s ∈ ball 0 1 :=
      (convex_ball (0 : R3) 1).lineMap_mem hη hη' (projIcc (0 : ℝ) 1 zero_le_one s).2
    have hζc : Continuous ζ := by unfold ζ; fun_prop
    have h0 : ζ 0 = η := by simp [ζ]
    have h1 : ζ 1 = η' := by simp [ζ]
    have hr := C.contMDiff_room.continuous.comp u.continuous_toFun
    have hg : Continuous fun q : ℝ × C.carrier k => C.toFun k (t, ζ q.1) q.2 :=
      (C.contMDiffOn_toFun k).continuousOn.comp_continuous
        (f := fun q : ℝ × C.carrier k => ((t, ζ q.1), q.2)) (by fun_prop)
        fun q => ⟨⟨trivial, hζ q.1⟩, trivial⟩
    obtain ⟨Y, hY, hY'⟩ := C.exists_isCompact k {t} isCompact_singleton (range (C.room ∘ u.toFun))
      (range_comp_subset_range _ _) (isCompact_range hr)
    have h2 := HasHits.of_homotopy (n := n) (o := C.orientation k) isOpen_univ
      (f := fun _ => C.room ∘ u.toFun) (g := fun s => C.toFun k (t, ζ s))
      (hr.comp continuous_snd).continuousOn hg ?_ (h0.symm ▸ h)
    · exact h1 ▸ h2
    · convert (isCompact_Icc.prod (isCompact_univ.prod hY)).inter_right
        (t := {q : ℝ × u.carrier × C.carrier k |
          C.room (u.toFun q.2.1) = C.toFun k (t, ζ q.1) q.2.2})
        (isClosed_eq (hr.comp (by fun_prop)) (hg.comp (f := fun q : ℝ × u.carrier × C.carrier k =>
          (q.1, q.2.2)) (by fun_prop))) using 1
      ext q
      constructor
      · rintro ⟨h3, -, -, h4⟩
        exact ⟨⟨h3, trivial, hY' t rfl _ (hζ _) _ ⟨_, h4⟩⟩, h4⟩
      · rintro ⟨⟨h3, -, -⟩, h4⟩
        refine ⟨h3, ⟨trivial, ?_⟩, ?_, h4⟩
        · rw [← (𝓡∂ 2).compl_boundary]
          intro h5
          obtain ⟨m, hm⟩ := u.mapsTo_boundary h5
          exact C.notMem k t _ (hζ _) _ m (fun h6 => hk _ m h6 hm.symm)
            (h4.symm.trans (congrArg C.room hm.symm))
        · rw [← (𝓡∂ 4).compl_boundary]
          intro h5
          obtain ⟨m, hm⟩ := mem_range_core (hζ _) h5
          exact hk _ ⟨m, C.piece_le k m.2⟩ ((C.mem_piece_iff m (C.piece_le k m.2) k).1 m.2)
            (C.isOpenEmbedding_room.injective (h4.trans hm.symm))
  classical
  exact congrArg (fun P : ℤ → Prop => if h : ∃ n, P n then h.choose else 0)
    (funext fun n => propext ⟨key hη hη', key hη' hη⟩)

end BareCurves
