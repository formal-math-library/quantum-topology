/-
The marks of a smooth disoriented surface on the surface cut open along the seams.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Cut
import Canon.Lemmas.Checks.DisorientedCobordism.TypeDatum
import Canon.Lemmas.Checks.OpenClosed.CollarFaces
import Canon.Lemmas.OpenClosedTFT.Boundary.MarkedArcs
import Canon.Lemmas.OpenClosedTFT.Smoothing.Lift

/-!
# The marks on the surface cut open

Over a mark of a smooth disoriented surface lie the ends of the two sides of one seam arc, and each
interval of the ends of the surface leads from one seam side to another.
-/

open Set Function Topology Module Manifold Filter Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

section Sign

/-- Close to a simple zero a function has the sign that its derivative says. -/
theorem eventually_pos_iff_deriv {f : ℝ → ℝ} {f' t₀ : ℝ} {A : Set ℝ}
    (h : HasDerivWithinAt f f' A t₀) (h0 : f t₀ = 0) (h1 : f' ≠ 0) :
    ∀ᶠ t in 𝓝[A \ {t₀}] t₀, 0 < f t ↔ 0 < f' * (t - t₀) := by
  have h2 := (hasDerivWithinAt_iff_tendsto_slope.1 h).mul_const f'
  filter_upwards [h2.eventually_const_lt (mul_self_pos.2 h1), self_mem_nhdsWithin] with t ht hA
  have h3 : t - t₀ ≠ 0 := sub_ne_zero.2 hA.2
  refine pos_iff_pos_of_mul_pos ?_
  have h4 : f t * (f' * (t - t₀)) = slope f t₀ t * f' * ((t - t₀) * (t - t₀)) := by
    rw [slope_def_field, h0]
    field_simp
    ring
  rw [h4]
  exact mul_pos ht (mul_self_pos.2 h3)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {d : Khovanov.DisorientedManifold (𝓡∂ 2) X}

/-- A curve that starts or finishes on the seam, with a velocity that points to a side of it, is
close to that time on this side. -/
theorem IsDefiningFunction.eventually_curve {φ : X → ℝ} {γ : ℝ → X} {t₀ : ℝ} {b : Bool}
    (hφ : IsDefiningFunction d φ (γ t₀)) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1))
    (h : (t₀ = 0 ∧ PointsToSide d (γ t₀) (curveVelocity γ t₀) b) ∨
      (t₀ = 1 ∧ PointsToSide d (γ t₀) (-curveVelocity γ t₀) b)) :
    ∀ᶠ t in 𝓝[Icc 0 1 \ {t₀}] t₀, 0 < φ (γ t) ↔ b = true := by
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (γ t₀)
  let v : EuclideanSpace ℝ (Fin 2) := curveVelocity γ t₀
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t₀
  have hm : HasFDerivWithinAt (φ ∘ γ) (D.comp L) (Icc 0 1) t₀ :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivAt.comp_hasMFDerivWithinAt t₀
      (hφ.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      (hγ.mdifferentiableOn (by simp) t₀ ht₀).hasMFDerivWithinAt)
  have hd : HasDerivWithinAt (φ ∘ γ) (D v) (Icc 0 1) t₀ := hm.hasDerivWithinAt
  have h0 : (φ ∘ γ) t₀ = 0 := hφ.eq_zero_iff.self_of_nhds.2 hφ.mem_seam
  have hfr (w : EuclideanSpace ℝ (Fin 2)) : w ∈ d.fringe (γ t₀) hφ.mem_seam ↔ 0 < D w := by
    rw [hφ.fringe_eq]
    rfl
  have hneg : D (-v) = -D v := map_neg D v
  have key : ∀ w : EuclideanSpace ℝ (Fin 2), PointsToSide d (γ t₀) w b →
      D w ≠ 0 ∧ (0 < D w ↔ b = true) := by
    rintro w ⟨hx, hw⟩
    cases b
    · have h1 : 0 < D (-w) := (hfr _).1 hw
      rw [map_neg, neg_pos] at h1
      exact ⟨h1.ne, by simp [h1.le]⟩
    · have h1 : 0 < D w := (hfr _).1 hw
      exact ⟨h1.ne', by simp [h1]⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · obtain ⟨h1, h2⟩ := key v h
    filter_upwards [eventually_pos_iff_deriv hd h0 h1, self_mem_nhdsWithin] with t ht hA
    have ht0 : 0 < t := lt_of_le_of_ne hA.1.1 (Ne.symm hA.2)
    rw [sub_zero, mul_pos_iff_of_pos_right ht0] at ht
    exact ht.trans h2
  · obtain ⟨h1, h2⟩ := key (-v) h
    rw [hneg] at h1 h2
    filter_upwards [eventually_pos_iff_deriv hd h0 (neg_ne_zero.1 h1), self_mem_nhdsWithin]
      with t ht hA
    have ht1 : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne hA.1.2 hA.2)
    rw [← neg_sub, mul_neg, ← neg_mul, mul_pos_iff_of_pos_right ht1] at ht
    exact ht.trans h2

end Sign

namespace SmoothCobordism

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

/-- Different marks are different points. -/
theorem injective_mark : Injective M.mark := fun m m' h =>
  Sum.inl_injective (M.bijOn_boundary.injOn (mem_univ (inl m)) (mem_univ (inl m')) h)

/-- The circles and the intervals of the ends do not meet. -/
theorem circle_ne_interval (c : S.Circle ⊕ T.Circle) (z : Circle) (i : EndInterval S T) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : M.circle c z ≠ M.interval i t := by
  intro h
  let p : EndInterval S T × Ioo (0 : ℝ) 1 := (i, ⟨t, ht⟩)
  exact Sum.inl_ne_inr (Sum.inr_injective (M.bijOn_boundary.injOn
    (mem_univ (inr (inl (c, z)))) (mem_univ (inr (inr p))) h))

namespace Cut

variable (C : M.Cut)

/-- The time at which the side of a seam arc, directed from the entry to the exit, is at its
entry or exit mark. -/
def time (e : Bool) : Icc (0 : ℝ) 1 := if e then 0 else 1

/-- The entry or exit mark of a seam arc. -/
def endMark (a : C.Arc) (e : Bool) : EndMark S T := if e then C.start a else C.finish a

theorem isEntry_endMark (a : C.Arc) (e : Bool) : (C.endMark a e).isEntry = e := by
  cases e
  · exact C.isEntry_finish a
  · exact C.isEntry_start a

theorem glue_time (a : C.Arc) (b e : Bool) :
    C.glue (C.surface.intervalEnd (a, b) (time e)) = M.mark (C.endMark a e) := by
  cases e
  · exact C.glue_finish a b
  · exact C.glue_start a b

/-- The marked intervals do not meet and have no double points. -/
theorem intervalEnd_injective {a a' : C.Arc} {b b' : Bool} {s s' : Icc (0 : ℝ) 1}
    (h : C.surface.intervalEnd (a, b) s = C.surface.intervalEnd (a', b') s') :
    (a, b) = (a', b') ∧ s = s' := by
  by_cases hne : (a, b) = (a', b')
  · refine ⟨hne, ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    exact congrArg Prod.snd (C.surface.injective_intervalCollar _ h)
  · exact absurd h (fun h => Set.disjoint_left.1 (C.surface.disjoint_interval hne) ⟨_, rfl⟩
      ⟨_, h.symm⟩)

/-- A corner of the surface cut open is the end of a side of a seam arc. -/
theorem exists_eq_of_isCornerPoint {x : C.surface.carrier} (h : IsCornerPoint x) :
    ∃ a b e, x = C.surface.intervalEnd (a, b) (time e) := by
  obtain ⟨⟨a, b⟩, p, hp, rfl⟩ := C.surface.corner_mem x h
  have h1 := exists_eq_bottom_of_mem_stripCorners hp
  rw [h1]
  rcases hp with hp | hp
  · exact ⟨a, b, true, congrArg (C.surface.intervalEnd _) (Subtype.ext (congrArg Complex.re hp))⟩
  · exact ⟨a, b, false, congrArg (C.surface.intervalEnd _) (Subtype.ext (congrArg Complex.re hp))⟩

/-- The ends of the intervals of the ends are ends of sides of seam arcs. -/
theorem exists_freeCollar_eq (i : EndInterval S T) {t : Icc (0 : ℝ) 1} (ht : t = 0 ∨ t = 1) :
    ∃ a b e, C.freeCollar i (halfLineMk 0, t) = C.surface.intervalEnd (a, b) (time e) :=
  C.exists_eq_of_isCornerPoint (((C.isLocalDiffeomorph_freeCollar i _).isCornerPoint_iff).2
    ((Checks.isCornerPoint_prod_iff _ _).2 ⟨rfl, by rw [boundary_Icc]; exact ht⟩))

/-- Over the end of a side of a seam arc lies only the end of the other side. -/
theorem exists_eq_of_glue_eq {x : C.surface.carrier} {a : C.Arc} {b : Bool} {s : Icc (0 : ℝ) 1}
    (h : C.glue x = C.glue (C.surface.intervalEnd (a, b) s)) :
    ∃ b', x = C.surface.intervalEnd (a, b') s := by
  rcases C.eq_or_of_glue_eq _ _ h with h | ⟨a', b', s', rfl, h'⟩ | ⟨l, b', z, -, h'⟩
  · exact ⟨b, h⟩
  · obtain ⟨h1, rfl⟩ := C.intervalEnd_injective h'
    obtain ⟨rfl, -⟩ := Prod.mk.inj h1
    exact ⟨b', rfl⟩
  · exact absurd h' (fun h => Set.disjoint_left.1 (C.surface.disjoint_circle_interval _ _)
      ⟨_, h.symm⟩ ⟨_, rfl⟩)

/-- A point over a mark is the end of a side of a seam arc. -/
theorem exists_eq_of_glue_eq_mark {x : C.surface.carrier} {m : EndMark S T}
    (h : C.glue x = M.mark m) :
    ∃ a b, x = C.surface.intervalEnd (a, b) (time m.isEntry) ∧ C.endMark a m.isEntry = m := by
  obtain ⟨i, t, ht, hm⟩ : ∃ (i : EndInterval S T) (t : Icc (0 : ℝ) 1),
      (t = 0 ∨ t = 1) ∧ M.interval i t = M.mark m := by
    obtain ⟨i, h | h⟩ := exists_start_or_finish m true
    · exact ⟨i, 0, .inl rfl, (M.interval_zero i).trans (by rw [h])⟩
    · exact ⟨i, 1, .inr rfl, (M.interval_one i).trans (by rw [h])⟩
  obtain ⟨a, b, e, hc⟩ := C.exists_freeCollar_eq i ht
  have hg : C.glue (C.surface.intervalEnd (a, b) (time e)) = M.mark m := by
    rw [← hc, C.glue_freeCollar_zero, hm]
  obtain ⟨b', rfl⟩ := C.exists_eq_of_glue_eq (h.trans hg.symm)
  have he : C.endMark a e = m := injective_mark ((C.glue_time a b e).symm.trans hg)
  have he' : e = m.isEntry := by rw [← he, C.isEntry_endMark]
  rw [← he']
  exact ⟨a, b', rfl, he⟩

/-- Every mark is the end of exactly one seam arc. -/
theorem existsUnique_arc (m : EndMark S T) : ∃! a, C.endMark a m.isEntry = m := by
  obtain ⟨x, hx⟩ := C.surjective_glue (M.mark m)
  obtain ⟨a, b, -, ha⟩ := C.exists_eq_of_glue_eq_mark hx
  refine ⟨a, ha, fun a' ha' => ?_⟩
  have h := (C.glue_time a' true m.isEntry).trans
    ((congrArg M.mark (ha'.trans ha.symm)).trans (C.glue_time a true m.isEntry).symm)
  obtain ⟨b', h'⟩ := C.exists_eq_of_glue_eq h
  exact (Prod.mk.inj (C.intervalEnd_injective h').1).1

/-- The seam arc that ends at a mark. -/
def arcAt (m : EndMark S T) : C.Arc := (C.existsUnique_arc m).choose

theorem endMark_arcAt (m : EndMark S T) : C.endMark (C.arcAt m) m.isEntry = m :=
  (C.existsUnique_arc m).choose_spec.1

theorem arcAt_endMark (a : C.Arc) (e : Bool) : C.arcAt (C.endMark a e) = a := by
  refine ((C.existsUnique_arc _).choose_spec.2 a ?_).symm
  show C.endMark a (C.endMark a e).isEntry = _
  rw [C.isEntry_endMark]

/-- The end of a side of the seam arc at a mark. -/
def corner (k : EndMark S T × Bool) : C.surface.carrier :=
  C.surface.intervalEnd (C.arcAt k.1, k.2) (time k.1.isEntry)

theorem corner_endMark (a : C.Arc) (b e : Bool) :
    C.corner (C.endMark a e, b) = C.surface.intervalEnd (a, b) (time e) := by
  show C.surface.intervalEnd (C.arcAt (C.endMark a e), b) (time (C.endMark a e).isEntry) = _
  rw [C.arcAt_endMark, C.isEntry_endMark]

theorem glue_corner (k : EndMark S T × Bool) : C.glue (C.corner k) = M.mark k.1 := by
  rw [corner, C.glue_time, C.endMark_arcAt]

/-- An interval of an end leads to the side of the seam that its velocity says. -/
theorem freeCollar_eq_corner (i : EndInterval S T) {t₀ : Icc (0 : ℝ) 1} {k : EndMark S T × Bool}
    (hm : M.interval i t₀ = M.mark k.1)
    (h : ((t₀ : ℝ) = 0 ∧ PointsToSide M.disorientation (M.interval i t₀)
        (curveVelocity (M.interval i) t₀) k.2) ∨
      ((t₀ : ℝ) = 1 ∧ PointsToSide M.disorientation (M.interval i t₀)
        (-curveVelocity (M.interval i) t₀) k.2)) :
    C.freeCollar i (halfLineMk 0, t₀) = C.corner k := by
  have hg := C.glue_freeCollar_zero i t₀
  obtain ⟨a, b, hx, ha⟩ := C.exists_eq_of_glue_eq_mark (hg.trans hm)
  obtain rfl : C.arcAt k.1 = a := by rw [← ha, C.arcAt_endMark]
  obtain ⟨φ, hφ⟩ := exists_isDefiningFunction (d := M.disorientation)
    (x := M.interval i t₀) (by rw [hm]; exact M.mark_mem_seam _)
  have h1 := hφ.eventually_curve (M.contMDiffOn_interval i) h
  have h2 : ∀ᶠ t : Icc (0 : ℝ) 1 in 𝓝 t₀, M.interval i t ∉ M.seam →
      (0 < φ (M.interval i t) ↔ b = true) := by
    have hc : Continuous fun t : Icc (0 : ℝ) 1 => C.freeCollar i (halfLineMk 0, t) :=
      (C.isLocalDiffeomorph_freeCollar i).contMDiff.continuous.comp (Continuous.prodMk_right _)
    rw [← hg, hx] at hφ
    have h3 := C.side_arc _ b _ φ hφ
    rw [← hx] at h3
    filter_upwards [hc.continuousAt.eventually h3] with t ht
    rwa [C.glue_freeCollar_zero] at ht
  have ht₀ : (t₀ : ℝ) = 0 ∨ (t₀ : ℝ) = 1 := h.imp And.left And.left
  have : (𝓝[Ioo (0 : ℝ) 1] (t₀ : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact t₀.2
  have hsub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 \ {(t₀ : ℝ)} := fun t ht =>
    ⟨Ioo_subset_Icc_self ht, fun h => by rcases ht₀ with h' | h' <;> simp_all⟩
  have h3 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (t₀ : ℝ), M.interval i t ∉ M.seam →
      (0 < φ (M.interval i t) ↔ b = true) := (eventually_nhds_subtype_iff _ _ _).1 h2
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := (((h1.filter_mono (nhdsWithin_mono _ hsub)).and
    (h3.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self))).and self_mem_nhdsWithin).exists
  have hb : b = k.2 := Bool.eq_iff_iff.2 ((ht2 (M.interval_notMem_seam i ht)).symm.trans ht1)
  rw [hx, hb]
  rfl

/-- An interval of an end starts where `S` or `T` prescribes. -/
theorem freeCollar_start (i : EndInterval S T) :
    C.freeCollar i (halfLineMk 0, 0) = C.corner i.start :=
  C.freeCollar_eq_corner i (M.interval_zero i) (.inl ⟨rfl, M.pointsToSide_start i⟩)

/-- An interval of an end finishes where `S` or `T` prescribes. -/
theorem freeCollar_finish (i : EndInterval S T) :
    C.freeCollar i (halfLineMk 0, 1) = C.corner i.finish :=
  C.freeCollar_eq_corner i (M.interval_one i) (.inr ⟨rfl, M.pointsToSide_finish i⟩)

/-- The ends of the seam sides are free boundary points. -/
theorem intervalEnd_time_mem_free (k : C.Arc × Bool) (e : Bool) :
    C.surface.intervalEnd k (time e) ∈ C.surface.free := by
  refine C.surface.mem_free_iff.2 ⟨C.surface.intervalEnd_mem_edge k _, fun c z h => ?_,
    fun k' s hs h => ?_⟩
  · exact Set.disjoint_left.1 (C.surface.disjoint_circle_interval c k) ⟨_, h⟩ ⟨_, rfl⟩
  · obtain ⟨-, rfl⟩ := C.intervalEnd_injective h
    cases e <;> simp [time] at hs

/-- The intervals of the ends are free boundary. -/
theorem freeCollar_mem_free (i : EndInterval S T) (s : Icc (0 : ℝ) 1) :
    C.freeCollar i (halfLineMk 0, s) ∈ C.surface.free := by
  rcases eq_or_ne s 0 with rfl | h0
  · rw [C.freeCollar_start]
    exact C.intervalEnd_time_mem_free _ _
  rcases eq_or_ne s 1 with rfl | h1
  · rw [C.freeCollar_finish]
    exact C.intervalEnd_time_mem_free _ _
  have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm),
    lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)⟩
  have hns : C.glue (C.freeCollar i (halfLineMk 0, s)) ∉ M.seam := by
    rw [C.glue_freeCollar_zero]
    exact M.interval_notMem_seam i hs
  refine C.surface.mem_free_iff.2 ⟨?_, fun c z h => ?_, fun k t _ h => ?_⟩
  · refine ((C.isLocalDiffeomorph_freeCollar i _).isBoundaryPoint_iff (by simp)).1 ?_
    show (halfLineMk 0, s) ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _
    rw [ModelWithCorners.boundary_prod]
    exact .inr ⟨(MarkedSurface.isBoundaryPoint_halfLine_iff _).2 rfl, mem_univ _⟩
  · rcases c with ⟨l, b⟩ | c
    · exact hns ((C.glue_mem_seam_iff _).2 (.inr ⟨l, b, z, h.symm⟩))
    · obtain ⟨z, rfl⟩ := (OverHalfSpace.diffeomorph 1 Circle ∞).surjective z
      have h2 := (congrArg C.glue h.symm).trans (C.glue_circle c z)
      rw [C.glue_freeCollar_zero] at h2
      exact circle_ne_interval c _ i hs h2.symm
  · exact hns ((C.glue_mem_seam_iff _).2 (.inl ⟨k.1, k.2, t, h.symm⟩))

/-- Off the seams the gluing map is injective. -/
theorem eq_of_glue_eq {x y : C.surface.carrier} (h : C.glue x = C.glue y)
    (hx : C.glue x ∉ M.seam) : x = y := by
  rcases C.eq_or_of_glue_eq x y h with h | ⟨a, b, s, h, -⟩ | ⟨l, b, z, h, -⟩
  · exact h
  · exact absurd ((C.glue_mem_seam_iff x).2 (.inl ⟨a, b, s, h⟩)) hx
  · exact absurd ((C.glue_mem_seam_iff x).2 (.inr ⟨l, b, z, h⟩)) hx

/-- The end of a seam side is free boundary. -/
theorem corner_mem_free (k : EndMark S T × Bool) : C.corner k ∈ C.surface.free :=
  C.intervalEnd_time_mem_free _ _

/-- An interval of an end lies in one component of the free boundary, that of its start. -/
theorem mk_freeCollar_eq (i : EndInterval S T) (s : Icc (0 : ℝ) 1) :
    ConnectedComponents.mk (⟨_, C.freeCollar_mem_free i s⟩ : C.surface.free) =
      ConnectedComponents.mk ⟨_, C.corner_mem_free i.start⟩ := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h := MarkedSurface.mk_eq_mk_of_preconnectedSpace
    (f := fun s => (⟨_, C.freeCollar_mem_free i s⟩ : C.surface.free)) (Continuous.subtype_mk
    ((C.isLocalDiffeomorph_freeCollar i).contMDiff.continuous.comp (Continuous.prodMk_right _)) _)
    s 0
  simpa only [C.freeCollar_start] using h

/-- The two ends of an interval of an end lie in one component of the free boundary. -/
theorem mk_corner_eq (i : EndInterval S T) :
    ConnectedComponents.mk (⟨_, C.corner_mem_free i.start⟩ : C.surface.free) =
      ConnectedComponents.mk ⟨_, C.corner_mem_free i.finish⟩ := by
  have h := C.mk_freeCollar_eq i 1
  simp only [C.freeCollar_finish] at h
  exact h.symm

/-- The circles of the ends are marked circles. -/
theorem exists_glue_circleEnd_eq (c : S.Circle ⊕ T.Circle) (z : Circle) :
    ∃ w, C.glue (C.surface.circleEnd (inr c) w) = M.circle c z := by
  refine ⟨_, (C.glue_circle c (if c.isRight then z⁻¹ else z)).trans ?_⟩
  split_ifs <;> simp

section FreeArcs

variable (A : BoundaryArcs C.surface.free (C.Arc × Bool))
  (hs : ∀ a, (A.start a : C.surface.carrier) = C.surface.intervalEnd a 0)
  (hf : ∀ a, (A.finish a : C.surface.carrier) = C.surface.intervalEnd a 1)

include hs in
/-- At an entry a side of a seam starts. -/
theorem start_arcAt {k : EndMark S T × Bool} (h : k.1.isEntry = true) :
    A.start (C.arcAt k.1, k.2) = ⟨_, C.corner_mem_free k⟩ := by
  refine Subtype.ext ((hs _).trans ?_)
  show _ = C.surface.intervalEnd (C.arcAt k.1, k.2) (time k.1.isEntry)
  rw [h]
  rfl

include hf in
/-- At an exit a side of a seam finishes. -/
theorem finish_arcAt {k : EndMark S T × Bool} (h : k.1.isEntry = false) :
    A.finish (C.arcAt k.1, k.2) = ⟨_, C.corner_mem_free k⟩ := by
  refine Subtype.ext ((hf _).trans ?_)
  show _ = C.surface.intervalEnd (C.arcAt k.1, k.2) (time k.1.isEntry)
  rw [h]
  rfl

include hs hf

/-- If an interval of an end joins an exit to an entry, the side of the seam at the entry is the
successor of that at the exit. -/
theorem succ_arcAt {k k' : EndMark S T × Bool} (h : k.1.isEntry = false) (h' : k'.1.isEntry = true)
    (hk : ∃ i : EndInterval S T, i.start = k ∧ i.finish = k' ∨ i.finish = k ∧ i.start = k') :
    A.succ (C.arcAt k.1, k.2) = (C.arcAt k'.1, k'.2) := by
  rw [A.succ_eq_iff, C.finish_arcAt A hf h, C.start_arcAt A hs h']
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hk
  · exact C.mk_corner_eq i
  · exact (C.mk_corner_eq i).symm

/-- The free arc from the side `(a, b)` to its successor is an interval of an end, directed
either way. -/
theorem exists_succ (a : C.Arc × Bool) : ∃ i : EndInterval S T,
    (i.start = (C.finish a.1, a.2) ∧ i.finish = (C.start (A.succ a).1, (A.succ a).2)) ∨
      i.finish = (C.finish a.1, a.2) ∧ i.start = (C.start (A.succ a).1, (A.succ a).2) := by
  have h0 := C.isEntry_finish a.1
  have h1 : (C.arcAt (C.finish a.1), a.2) = a := Prod.ext (C.arcAt_endMark a.1 false) rfl
  have key : ∀ k' : EndMark S T × Bool, k'.1.isEntry = true →
      (∃ i : EndInterval S T, i.start = (C.finish a.1, a.2) ∧ i.finish = k' ∨
        i.finish = (C.finish a.1, a.2) ∧ i.start = k') →
      k' = (C.start (A.succ a).1, (A.succ a).2) := by
    intro k' hk' h
    have h2 := C.succ_arcAt A hs hf (k := (C.finish a.1, a.2)) h0 hk' h
    rw [h1] at h2
    have h3 := C.endMark_arcAt k'.1
    rw [hk'] at h3
    rw [h2]
    exact Prod.ext h3.symm rfl
  obtain ⟨i, hi | hi⟩ := exists_start_or_finish (C.finish a.1) a.2
  · exact ⟨i, .inl ⟨hi, key _ (by rw [i.isEntry_finish, hi, h0]; rfl) ⟨i, .inl ⟨hi, rfl⟩⟩⟩⟩
  · refine ⟨i, .inr ⟨hi, key _ ?_ ⟨i, .inr ⟨hi, rfl⟩⟩⟩⟩
    have h2 := i.isEntry_finish
    rw [hi, h0] at h2
    simpa using h2.symm

/-- The whole free boundary is made of intervals of the ends. -/
theorem isEmpty_window : IsEmpty A.Window := by
  refine ⟨fun ⟨c, hc⟩ => hc ?_⟩
  -- the ends of the sides of the seams are ends of arcs
  have hcorner : ∀ k, ConnectedComponents.mk (⟨_, C.corner_mem_free k⟩ : C.surface.free) ∈
      range fun a => ConnectedComponents.mk (A.finish a) := by
    intro k
    rcases h : k.1.isEntry with _ | _
    · exact ⟨_, congrArg ConnectedComponents.mk (C.finish_arcAt A hf h)⟩
    · rw [← A.range_mk_start]
      exact ⟨_, congrArg ConnectedComponents.mk (C.start_arcAt A hs h)⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨hxe, hxc, hxi⟩ := C.surface.mem_free_iff.1 hx
  by_cases hxs : C.glue x ∈ M.seam
  · rcases (C.glue_mem_seam_iff x).1 hxs with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
    · obtain ⟨e, rfl⟩ : ∃ e, s = time e := by
        by_contra! h
        exact hxi (a, b) s ⟨lt_of_le_of_ne s.2.1 fun h' => h true (Subtype.ext h'.symm),
          lt_of_le_of_ne s.2.2 fun h' => h false (Subtype.ext h')⟩ rfl
      simpa only [C.corner_endMark] using hcorner (C.endMark a e, b)
    · exact absurd rfl (hxc _ z)
  · obtain ⟨y, -, hy⟩ := M.bijOn_boundary.surjOn
      (((C.isLocalDiffeomorphAt_glue x hxs).isBoundaryPoint_iff (by simp)).1 hxe)
    rcases y with m | ⟨c, z⟩ | ⟨i, t, ht⟩
    · exact absurd (hy ▸ M.mark_mem_seam m) hxs
    · obtain ⟨w, hw⟩ := C.exists_glue_circleEnd_eq c z
      exact absurd (C.eq_of_glue_eq (hy.symm.trans hw.symm) hxs).symm (hxc _ w)
    · obtain rfl := C.eq_of_glue_eq
        (hy.symm.trans (C.glue_freeCollar_zero i ⟨t, Ioo_subset_Icc_self ht⟩).symm) hxs
      rw [C.mk_freeCollar_eq]
      exact hcorner _

end FreeArcs

end Cut

end SmoothCobordism

end ClarkMorrisonWalker
