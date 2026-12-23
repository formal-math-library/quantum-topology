/-
The smooth disoriented surface glued from a pattern.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Checks.DisorientedCobordism.Directed
import Canon.Lemmas.Checks.DisorientedCobordism.Pattern
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Smooth disoriented surfaces from patterns

The surface of a pattern with the sides of the seams glued is a smooth disoriented surface, and the
pattern is this surface cut open.

## Main definitions

* `ClarkMorrisonWalker.Pattern.Gluing.cobordism`: the smooth disoriented surface.
* `ClarkMorrisonWalker.Pattern.Gluing.cut`: the surface cut open along its seams.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

/-- A function on a strip which vanishes on an end of the strip and is nowhere negative, and whose
differential there is not zero, grows from that end. -/
theorem fderivWithin_strip_pos {F : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → ℝ} {e : Icc (0 : ℝ) 1}
    {r : ℝ} (hr : (e : ℝ) + r ∈ Icc (0 : ℝ) 1) (hr0 : r ≠ 0)
    (hF : MDifferentiableAt quarterPlane 𝓘(ℝ, ℝ) F (halfLineMk 0, e))
    (hD : mfderiv quarterPlane 𝓘(ℝ, ℝ) F (halfLineMk 0, e) ≠ 0)
    (h0 : ∀ᶠ q in 𝓝 (halfLineMk 0), F (q, e) = 0) (hpos : ∀ᶠ p in 𝓝 (halfLineMk 0, e), 0 ≤ F p) :
    0 < fderivWithin ℝ (fun t => F (halfLineMk 0, projIcc 0 1 zero_le_one t)) (Icc 0 1) e r := by
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv quarterPlane 𝓘(ℝ, ℝ) F (halfLineMk 0, e)
  have he : projIcc 0 1 zero_le_one (e : ℝ) = e := projIcc_val _ _
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (e : ℝ)
  have hp : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) (e : ℝ) L :=
    ((contMDiffOn_projIcc (n := ∞) _ e.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) (e : ℝ) := uniqueDiffOn_Icc one_pos _ e.2
  have hL : L r ≠ 0 := fun hL => by
    have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
        (projIcc 0 1 zero_le_one (e : ℝ)) :=
      (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
    let V : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (projIcc 0 1 zero_le_one (e : ℝ))
    have h2 : HasFDerivWithinAt (Subtype.val ∘ projIcc (0 : ℝ) 1 zero_le_one) (V ∘L L)
        (Icc (0 : ℝ) 1) (e : ℝ) := (h1.hasMFDerivAt.comp_hasMFDerivWithinAt _ hp).hasFDerivWithinAt
    have h3 : HasFDerivWithinAt (Subtype.val ∘ projIcc (0 : ℝ) 1 zero_le_one)
        (ContinuousLinearMap.id ℝ ℝ) (Icc (0 : ℝ) 1) (e : ℝ) :=
      (hasFDerivAt_id _).hasFDerivWithinAt.congr
        (fun t ht => congrArg Subtype.val (projIcc_of_mem _ ht))
        (congrArg Subtype.val (projIcc_of_mem _ e.2))
    have h4 : V (L r) = r := DFunLike.congr_fun (hu.eq h2 h3) r
    exact hr0 (h4.symm.trans ((congrArg V hL).trans (map_zero V)))
  have hF' : HasFDerivWithinAt (fun t : ℝ => F (halfLineMk 0, projIcc 0 1 zero_le_one t))
      (D ∘L (ContinuousLinearMap.inr ℝ _ _ ∘L L)) (Icc 0 1) e := by
    have h1 : HasMFDerivAt quarterPlane 𝓘(ℝ, ℝ) F
        (halfLineMk 0, projIcc 0 1 zero_le_one (e : ℝ)) D := by
      rw [he]
      exact hF.hasMFDerivAt
    have h2 := h1.comp_hasMFDerivWithinAt (e : ℝ)
      ((hasMFDerivWithinAt_const (halfLineMk 0) _ _).prodMk hp)
    exact h2.hasFDerivWithinAt
  rw [hF'.fderivWithin hu]
  refine lt_of_le_of_ne ?_ fun h => hD ?_
  · have hmin : IsLocalMinOn (fun t : ℝ => F (halfLineMk 0, projIcc 0 1 zero_le_one t)) (Icc 0 1)
        e := by
      have h1 : ContinuousAt (fun t : ℝ => ((halfLineMk 0, projIcc 0 1 zero_le_one t) :
          EuclideanHalfSpace 1 × Icc (0 : ℝ) 1)) e :=
        (continuous_const.prodMk continuous_projIcc).continuousAt
      have h2 : ∀ᶠ t : ℝ in 𝓝 e, 0 ≤ F (halfLineMk 0, projIcc 0 1 zero_le_one t) :=
        h1.eventually (by simpa only [he] using hpos)
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (h2.mono fun t ht => ?_)
      simpa only [he, h0.self_of_nhds] using ht
    exact hmin.hasFDerivWithinAt_nonneg hF' (mem_posTangentConeAt_of_segment_subset
      ((convex_Icc _ _).segment_subset e.2 hr))
  · have h1 : ∀ u, D (u, 0) = 0 := fun u => by
      have h2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun q : EuclideanHalfSpace 1 => F (q, e))
          (halfLineMk 0) (D ∘L ContinuousLinearMap.inl ℝ _ _) :=
        hF.hasMFDerivAt.comp (halfLineMk 0) ((hasMFDerivAt_id _).prodMk (hasMFDerivAt_const e _))
      exact DFunLike.congr_fun (hasMFDerivAt_unique h2
        ((hasMFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq h0)) u
    have h2 : ∀ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), D p = 0 := fun ⟨u, v⟩ => by
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin hL v
      have h3 : (u, c • L r) = (u, 0) + c • (0, L r) := by simp
      rw [h3, map_add, map_smul, h1, zero_add, show D (0, L r) = 0 from h.symm, smul_zero]
    exact ContinuousLinearMap.ext h2

namespace Pattern.Gluing

open OpenClosedTFT SmoothCobordism.Cut

variable {S T : DisorientedSmoothing} {P : Pattern S T} (G : P.Gluing)

instance : TopologicalSpace G.carrier := G.topologicalSpace

instance : T2Space G.carrier := G.t2Space

instance : CompactSpace G.carrier := G.compactSpace

instance : ChartedSpace (EuclideanHalfSpace 2) G.carrier := G.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ G.carrier := G.isManifold

/-- The marks of the two ends. -/
def mark (m : EndMark S T) : G.carrier :=
  G.glue (P.surface.intervalEnd ((P.endMark.symm m).1, true) (time (P.endMark.symm m).2))

/-- The circles without marks of the two ends. -/
def circle (c : S.Circle ⊕ T.Circle) (z : Circle) : G.carrier :=
  G.glue (P.surface.circleEnd (inr c)
    (OverHalfSpace.diffeomorph 1 Circle ∞ (if c.isRight then z⁻¹ else z)))

/-- The intervals of the two ends. -/
def interval (i : EndInterval S T) (t : ℝ) : G.carrier :=
  G.glue (P.freeCollar i (halfLineMk 0, projIcc 0 1 zero_le_one t))

theorem contMDiff_circle (c : S.Circle ⊕ T.Circle) : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (G.circle c) := by
  have h : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => if c.isRight then z⁻¹ else z := by
    split_ifs
    exacts [contMDiff_inv (𝓡 1) ∞, contMDiff_id]
  exact G.contMDiff_glue.comp ((P.surface.isLocalDiffeomorph_circleCollar _).contMDiff.comp
    (contMDiff_const.prodMk ((OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.comp h)))

theorem contMDiffOn_interval (i : EndInterval S T) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (G.interval i) (Icc 0 1) :=
  (G.contMDiff_glue.comp (P.isLocalDiffeomorph_freeCollar i).contMDiff).comp_contMDiffOn
    (contMDiffOn_const.prodMk contMDiffOn_projIcc)

theorem glue_intervalEnd_bool (a : P.Arc) (b : Bool) (s : Icc (0 : ℝ) 1) :
    G.glue (P.surface.intervalEnd (a, b) s) = G.glue (P.surface.intervalEnd (a, true) s) := by
  cases b
  exacts [G.glue_arc a false s, rfl]

theorem interval_zero (i : EndInterval S T) : G.interval i 0 = G.mark i.start.1 := by
  rw [interval, projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = 0 from rfl,
    P.freeCollar_start i (P.endMark.symm i.start.1) (P.endMark.apply_symm_apply _),
    glue_intervalEnd_bool]
  rfl

theorem interval_one (i : EndInterval S T) : G.interval i 1 = G.mark i.finish.1 := by
  rw [interval, projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) = 1 from rfl,
    P.freeCollar_finish i (P.endMark.symm i.finish.1) (P.endMark.apply_symm_apply _),
    glue_intervalEnd_bool]
  rfl

/-- The marked intervals do not meet and have no double points. -/
theorem intervalEnd_injective {a a' : P.Arc × Bool} {s s' : Icc (0 : ℝ) 1}
    (h : P.surface.intervalEnd a s = P.surface.intervalEnd a' s') : a = a' ∧ s = s' := by
  by_cases hne : a = a'
  · subst hne
    exact ⟨rfl, congrArg Prod.snd (P.surface.injective_intervalCollar _ h)⟩
  · exact absurd h fun h =>
      Set.disjoint_left.1 (P.surface.disjoint_interval hne) ⟨_, rfl⟩ ⟨_, h.symm⟩

/-- The marked circles do not meet and have no double points. -/
theorem circleEnd_injective {c c' : P.Loop × Bool ⊕ (S.Circle ⊕ T.Circle)}
    {z z' : OverHalfSpace 1 Circle}
    (h : P.surface.circleEnd c z = P.surface.circleEnd c' z') : c = c' ∧ z = z' := by
  by_cases hne : c = c'
  · subst hne
    exact ⟨rfl, congrArg Prod.snd (P.surface.injective_circleCollar _ h)⟩
  · exact absurd h fun h =>
      Set.disjoint_left.1 (P.surface.disjoint_circle hne) ⟨_, rfl⟩ ⟨_, h.symm⟩

theorem circleEnd_ne_intervalEnd (c : P.Loop × Bool ⊕ (S.Circle ⊕ T.Circle))
    (z : OverHalfSpace 1 Circle) (a : P.Arc × Bool) (s : Icc (0 : ℝ) 1) :
    P.surface.circleEnd c z ≠ P.surface.intervalEnd a s := fun h =>
  Set.disjoint_left.1 (P.surface.disjoint_circle_interval c a) ⟨_, h⟩ ⟨_, rfl⟩

/-- Off the seams the gluing map is injective. -/
theorem eq_of_glue_eq {x y : P.surface.carrier} (h : G.glue x = G.glue y)
    (hx : G.glue x ∉ G.disorientation.seam) : x = y := by
  rcases G.eq_or_of_glue_eq x y h with h | ⟨a, b, s, h, -⟩ | ⟨l, b, z, h, -⟩
  · exact h
  · exact absurd ((G.glue_mem_seam_iff x).2 (.inl ⟨a, b, s, h⟩)) hx
  · exact absurd ((G.glue_mem_seam_iff x).2 (.inr ⟨l, b, z, h⟩)) hx

theorem glue_circleEnd_notMem (c : S.Circle ⊕ T.Circle) (z : OverHalfSpace 1 Circle) :
    G.glue (P.surface.circleEnd (inr c) z) ∉ G.disorientation.seam := by
  rw [G.glue_mem_seam_iff]
  rintro (⟨a, b, s, h⟩ | ⟨l, b, w, h⟩)
  · exact circleEnd_ne_intervalEnd _ _ _ _ h
  · exact Sum.inr_ne_inl (circleEnd_injective h).1

theorem glue_freeCollar_mem_iff (i : EndInterval S T) (p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    G.glue (P.freeCollar i p) ∈ G.disorientation.seam ↔ p.2 = 0 ∨ p.2 = 1 := by
  rw [G.glue_mem_seam_iff, ← P.exists_intervalEnd_eq_iff i p]
  constructor
  · rintro (⟨a, b, s, h⟩ | ⟨l, b, z, h⟩)
    · exact ⟨(a, b), s, h.symm⟩
    · exact absurd h.symm (P.circleEnd_ne_freeCollar i p _ z)
  · rintro ⟨a, s, h⟩
    exact .inl ⟨a.1, a.2, s, h.symm⟩

theorem mark_mem (m : EndMark S T) : G.mark m ∈ G.disorientation.seam :=
  (G.glue_mem_seam_iff _).2 (.inl ⟨_, _, _, rfl⟩)

theorem interval_notMem (i : EndInterval S T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    G.interval i t ∉ G.disorientation.seam := by
  rw [interval, G.glue_freeCollar_mem_iff]
  have h : (projIcc 0 1 zero_le_one t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self ht))
  rintro (h' | h')
  · exact ht.1.ne' (h.symm.trans (congrArg Subtype.val h'))
  · exact ht.2.ne (h.symm.trans (congrArg Subtype.val h'))

theorem injective_mark : Injective G.mark := by
  intro m m' h
  have key : P.surface.intervalEnd ((P.endMark.symm m).1, true) (time (P.endMark.symm m).2) =
      P.surface.intervalEnd ((P.endMark.symm m').1, true) (time (P.endMark.symm m').2) := by
    rcases G.eq_or_of_glue_eq _ _ h with h | ⟨a, b, s, h, h'⟩ | ⟨l, b, z, h, -⟩
    · exact h
    · have h1 := congrArg Prod.snd (intervalEnd_injective h).1
      have h2 := congrArg Prod.snd (intervalEnd_injective h').1
      simp only at h1 h2
      simp [← h1] at h2
    · exact absurd h.symm (circleEnd_ne_intervalEnd _ _ _ _)
  obtain ⟨h1, h2⟩ := intervalEnd_injective key
  refine P.endMark.symm.injective (Prod.ext (Prod.mk.inj h1).1 ?_)
  generalize (P.endMark.symm m).2 = e at h2
  generalize (P.endMark.symm m').2 = e' at h2
  cases e <;> cases e' <;> simp [time] at h2 ⊢

theorem isBoundaryPoint_glue_iff {x : P.surface.carrier} (h : G.glue x ∉ G.disorientation.seam) :
    (𝓡∂ 2).IsBoundaryPoint (G.glue x) ↔ x ∈ P.surface.edge :=
  ((G.isLocalDiffeomorphAt_glue x h).isBoundaryPoint_iff (by simp)).symm

theorem freeCollar_mem_edge (i : EndInterval S T) (s : Icc (0 : ℝ) 1) :
    P.freeCollar i (halfLineMk 0, s) ∈ P.surface.edge := by
  refine ((P.isLocalDiffeomorph_freeCollar i _).isBoundaryPoint_iff (by simp)).1 ?_
  show _ ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary _
  rw [ModelWithCorners.boundary_prod]
  exact .inr ⟨(MarkedSurface.isBoundaryPoint_halfLine_iff _).2 rfl, mem_univ _⟩

/-- Every boundary point is a mark, or a point of a circle, or an inner point of an interval, and
this in one way. -/
theorem bijOn_boundary : BijOn
    (Sum.elim G.mark (Sum.elim (fun p : (S.Circle ⊕ T.Circle) × Circle => G.circle p.1 p.2)
      fun p : EndInterval S T × Ioo (0 : ℝ) 1 => G.interval p.1 p.2)) univ
    ((𝓡∂ 2).boundary G.carrier) := by
  have hproj : ∀ t : Ioo (0 : ℝ) 1,
      projIcc 0 1 zero_le_one (t : ℝ) = ⟨t, Ioo_subset_Icc_self t.2⟩ := fun t => projIcc_of_mem _ _
  refine ⟨?_, ?_, ?_⟩
  · rintro (m | ⟨c, z⟩ | ⟨i, t⟩) -
    · refine (G.isBoundaryPoint_glue_arc _ _).2 ?_
      generalize (P.endMark.symm m).2 = e
      cases e <;> simp [time]
    · exact (G.isBoundaryPoint_glue_iff (G.glue_circleEnd_notMem c _)).2
        (P.surface.circleEnd_mem_edge _ _)
    · exact (G.isBoundaryPoint_glue_iff (G.interval_notMem i t.2)).2 (freeCollar_mem_edge i _)
  · rintro (m | ⟨c, z⟩ | ⟨i, t⟩) - (m' | ⟨c', z'⟩ | ⟨i', t'⟩) - h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (G.injective_mark h)
    · exact absurd (h ▸ G.mark_mem m) (G.glue_circleEnd_notMem _ _)
    · exact absurd (h ▸ G.mark_mem m) (G.interval_notMem _ t'.2)
    · exact absurd (h ▸ G.mark_mem m') (G.glue_circleEnd_notMem _ _)
    · obtain ⟨h1, h2⟩ := circleEnd_injective (G.eq_of_glue_eq h (G.glue_circleEnd_notMem _ _))
      obtain rfl : c = c' := Sum.inr_injective h1
      have h3 := (OverHalfSpace.diffeomorph 1 Circle ∞).injective h2
      obtain rfl : z = z' := by
        split_ifs at h3
        exacts [inv_injective h3, h3]
      rfl
    · exact absurd (G.eq_of_glue_eq h (G.glue_circleEnd_notMem _ _))
        (P.circleEnd_ne_freeCollar _ _ _ _)
    · exact absurd (h ▸ G.mark_mem m') (G.interval_notMem _ t.2)
    · exact absurd (G.eq_of_glue_eq h.symm (G.glue_circleEnd_notMem _ _))
        (P.circleEnd_ne_freeCollar _ _ _ _)
    · have h1 := G.eq_of_glue_eq h (G.interval_notMem i t.2)
      by_cases hi : i = i'
      · subst hi
        have h2 := congrArg Prod.snd (P.injective_freeCollar i h1)
        simp only [hproj] at h2
        rw [Subtype.ext (Subtype.mk.inj h2)]
      · exact absurd h1 fun h => Set.disjoint_left.1 (P.disjoint_freeCollar hi) ⟨_, rfl⟩ ⟨_, h.symm⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := G.surjective_glue y
    by_cases hx : G.glue x ∈ G.disorientation.seam
    · rcases (G.glue_mem_seam_iff x).1 hx with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
      · obtain ⟨e, rfl⟩ : ∃ e, s = time e := by
          rcases (G.isBoundaryPoint_glue_arc _ _).1 hy with h | h
          exacts [⟨true, h⟩, ⟨false, h⟩]
        refine ⟨inl (P.endMark (a, e)), mem_univ _, ?_⟩
        rw [glue_intervalEnd_bool]
        show G.mark _ = _
        rw [mark, P.endMark.symm_apply_apply]
      · exact absurd hy (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (G.isInteriorPoint_glue_loop _ _))
    · have hxe := (G.isBoundaryPoint_glue_iff hx).1 hy
      by_cases hc : ∃ c z, P.surface.circleEnd c z = x
      · obtain ⟨⟨l, b⟩ | c, z, rfl⟩ := hc
        · exact absurd ((G.glue_mem_seam_iff _).2 (.inr ⟨l, b, z, rfl⟩)) hx
        · obtain ⟨z, rfl⟩ := (OverHalfSpace.diffeomorph 1 Circle ∞).surjective z
          refine ⟨inr (inl (c, if c.isRight then z⁻¹ else z)), mem_univ _, ?_⟩
          show G.circle _ _ = _
          rw [circle]
          split_ifs <;> simp
      have hf : x ∈ P.surface.free := P.surface.mem_free_iff.2 ⟨hxe, fun c z h => hc ⟨c, z, h⟩,
        fun a s _ h => hx ((G.glue_mem_seam_iff _).2 (.inl ⟨a.1, a.2, s, h.symm⟩))⟩
      obtain ⟨i, s, rfl⟩ := P.exists_freeCollar_eq x hf
      rw [G.glue_freeCollar_mem_iff, not_or] at hx
      refine ⟨inr (inr (i, ⟨s, lt_of_le_of_ne s.2.1 fun h => hx.1 (Subtype.ext h.symm),
        lt_of_le_of_ne s.2.2 fun h => hx.2 (Subtype.ext h)⟩)), mem_univ _, ?_⟩
      show G.interval i s = _
      rw [interval, projIcc_val]

/-- The bottom of a collar is directed as the boundary of the region if the collar reverses
orientation. -/
theorem directedAlong_glue {k : EuclideanHalfSpace 1 × ℝ → P.surface.carrier} {t : ℝ} {b : Bool}
    (hk : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) quarterPlane k (halfLineMk 0, t))
    (ho : (BordismB.halfLine.prod lineOrientation).PreservesAt
      (if b then -P.surface.orientation else P.surface.orientation) k (halfLineMk 0, t))
    (hb : k (halfLineMk 0, t) ∈ P.surface.edge)
    (hx : G.glue (k (halfLineMk 0, t)) ∉ G.disorientation.seam) :
    DirectedAlong G.disorientation (G.glue (k (halfLineMk 0, t)))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => G.glue (k (halfLineMk 0, s))) t (1 : ℝ)) b := by
  have hg : MDifferentiableAt quarterPlane (𝓡∂ 2) G.glue (k (halfLineMk 0, t)) :=
    G.contMDiff_glue.mdifferentiableAt (by simp)
  refine directedAlong_of_carriesOrientation (f := G.glue ∘ k) (hg.comp _ hk)
    ((G.isBoundaryPoint_glue_iff hx).2 hb) hx ?_
  have h1 : CarriesOrientation (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (E' := EuclideanSpace ℝ (Fin 2)) (P.surface.orientation.toFun _)
      (G.disorientation.orient _ hx)
      (mfderiv quarterPlane (𝓡∂ 2) G.glue (k (halfLineMk 0, t))) := G.orient_glue _ hx
  have h2 := mfderiv_comp (halfLineMk 0, t) hg hk
  rw [h2]
  cases b
  · exact CarriesOrientation.comp (E := EuclideanSpace ℝ (Fin 1) × ℝ)
      (E' := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (E'' := EuclideanSpace ℝ (Fin 2))
      h1 ho
  · exact CarriesOrientation.comp (E := EuclideanSpace ℝ (Fin 1) × ℝ)
      (E' := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (E'' := EuclideanSpace ℝ (Fin 2))
      h1.neg ho

theorem directedAlong_interval (i : EndInterval S T) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    DirectedAlong G.disorientation (G.interval i t) (curveVelocity (G.interval i) t) i.isRight := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t :=
    ((contMDiffOn_projIcc (n := ∞) t (Ioo_subset_Icc_self ht)).contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt (by simp)
  let k : EuclideanHalfSpace 1 × ℝ → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 :=
    Prod.map id (projIcc 0 1 zero_le_one)
  have hk : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) quarterPlane k (halfLineMk 0, t) :=
    mdifferentiableAt_id.prodMap hp
  have hf : MDifferentiableAt quarterPlane quarterPlane (P.freeCollar i) (k (halfLineMk 0, t)) :=
    (P.isLocalDiffeomorph_freeCollar i _).mdifferentiableAt (by simp)
  have h := G.directedAlong_glue (k := P.freeCollar i ∘ k) (t := t) (b := i.isRight)
    (hf.comp _ hk) (Orientation.PreservesAt.comp (P.preserves_freeCollar i _)
      ((BordismB.halfLine.preservesAt_id _).prodMap
        (Orientation.preservesAt_projIcc ht.1 ht.2) mdifferentiableAt_id hp) hf hk)
    (freeCollar_mem_edge i _) (G.interval_notMem i ht)
  have hv : curveVelocity (G.interval i) t = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (G.interval i) t (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      (mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
  rw [hv]
  exact h

/-- The circles of the target run against the marks, and so along the boundary of the regions. -/
theorem preservesAt_circle_lift (b : Bool) (t : ℝ) : lineOrientation.PreservesAt
    (if b then -Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation
      else Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation)
    (fun s : ℝ => OverHalfSpace.diffeomorph 1 Circle ∞
      (if b then (Circle.exp s)⁻¹ else Circle.exp s)) t := by
  have hd : ∀ z, MDifferentiableAt (𝓡 1) (𝓡∂ 1) (OverHalfSpace.diffeomorph 1 Circle ∞) z :=
    (OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable (by simp)
  have hp : Surface.circleOrientation.Preserves
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation)
      (OverHalfSpace.diffeomorph 1 Circle ∞) := Manifold.ModelChange.preserves_equiv _ _ _
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  cases b
  · exact Orientation.PreservesAt.comp (hp _) (Surface.preserves_circleExp t) (hd _) he
  · have hi : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) (Circle.exp t) :=
      (contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero
    exact Orientation.PreservesAt.comp ((Orientation.preservesAt_neg_neg_iff).2 (hp _))
      (Orientation.PreservesAt.comp (Surface.reverses_circleOrientation_inv _)
        (Surface.preserves_circleExp t) hi he) (hd _) (hi.comp _ he)

theorem directedAlong_circle (c : S.Circle ⊕ T.Circle) (t : ℝ) :
    DirectedAlong G.disorientation (G.circle c (Circle.exp t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => G.circle c (Circle.exp s)) t (1 : ℝ)) c.isRight := by
  let γ : ℝ → Manifold.OverHalfSpace 1 Circle := fun s =>
    OverHalfSpace.diffeomorph 1 Circle ∞ (if c.isRight then (Circle.exp s)⁻¹ else Circle.exp s)
  have he : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s : ℝ =>
      if c.isRight then (Circle.exp s)⁻¹ else Circle.exp s := by
    split_ifs
    exacts [(contMDiff_inv (𝓡 1) ∞).comp contMDiff_circleExp, contMDiff_circleExp]
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) γ t :=
    ((OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.comp he).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) quarterPlane (Prod.map id γ)
      ((halfLineMk 0, t) : EuclideanHalfSpace 1 × ℝ) := mdifferentiableAt_id.prodMap hγ
  have hc : MDifferentiableAt quarterPlane quarterPlane (P.surface.circleCollar (inr c))
      (Prod.map id γ (halfLineMk 0, t)) :=
    (P.surface.isLocalDiffeomorph_circleCollar _ _).mdifferentiableAt (by simp)
  refine G.directedAlong_glue (k := P.surface.circleCollar (inr c) ∘ Prod.map id γ) (hc.comp _ hk)
    ?_ (P.surface.circleEnd_mem_edge _ _) (G.glue_circleEnd_notMem c _)
  have h1 : (BordismB.halfLine.prod lineOrientation).PreservesAt (BordismB.halfLine.prod
      (if c.isRight then -Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation
        else Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation)) (Prod.map id γ)
      (halfLineMk 0, t) := (BordismB.halfLine.preservesAt_id _).prodMap
    (preservesAt_circle_lift c.isRight t) mdifferentiableAt_id hγ
  have h2 := P.surface.preserves_circleCollar (inr c) (halfLineMk 0, γ t)
  cases c
  · exact Orientation.PreservesAt.comp h2 h1 hc hk
  · refine Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.2 h2) ?_ hc hk
    rw [← Orientation.prod_neg]
    exact h1

/-- The height above a side of a seam arc, as a function on the surface. -/
theorem exists_height (a : P.Arc) (b : Bool) (s : Icc (0 : ℝ) 1) : ∃ φ,
    IsDefiningFunction G.disorientation φ (G.glue (P.surface.intervalEnd (a, b) s)) ∧
      ((∀ᶠ x in 𝓝 (P.surface.intervalEnd (a, b) s),
        0 ≤ (if b then 1 else -1) * φ (G.glue x)) ∧
      mfderiv quarterPlane 𝓘(ℝ, ℝ) (fun x => (if b then 1 else -1) * φ (G.glue x))
        (P.surface.intervalEnd (a, b) s) ≠ 0) := by
  obtain ⟨φ, hφ, h⟩ := G.exists_height_arc a b s
  have hg := P.surface.isLocalDiffeomorph_intervalCollar (a, b)
  have h' : ∀ᶠ p in 𝓝 (halfLineMk 0, s), (if b then 1 else -1) *
      φ (G.glue (P.surface.intervalCollar (a, b) p)) = 0 + 1 * halfLineCoord p.1 :=
    h.mono fun p hp => by
      rw [hp]
      cases b <;> simp
  refine ⟨φ, hφ, ?_, fun h0 => ?_⟩
  · refine (hg.isLocalHomeomorph.isOpenMap.nhds_le _) ?_
    exact h'.mono fun p hp => (halfLineCoord_nonneg p.1).trans_eq (by rw [hp, zero_add, one_mul])
  · have h1 : MDifferentiableAt quarterPlane 𝓘(ℝ, ℝ)
        (fun x => (if b then 1 else -1) * φ (G.glue x)) (P.surface.intervalEnd (a, b) s) :=
      mdifferentiableAt_const.mul ((hφ.contMDiffAt.mdifferentiableAt (by simp)).comp _
        (G.contMDiff_glue.mdifferentiableAt (by simp)))
    have h2 := mfderiv_comp (halfLineMk 0, s) h1 ((hg _).mdifferentiableAt (by simp))
    replace h0 : mfderiv quarterPlane 𝓘(ℝ, ℝ) (fun x => (if b then 1 else -1) * φ (G.glue x))
      (P.surface.intervalCollar (a, b) (halfLineMk 0, s)) = 0 := h0
    rw [h0] at h2
    have h3 := mfderiv_affine_halfLineCoord_apply (J := 𝓡∂ 1) 0 1 (halfLineMk 0, s)
    rw [← Filter.EventuallyEq.mfderiv_eq h'] at h3
    exact one_ne_zero (α := ℝ) (h3.symm.trans (DFunLike.congr_fun h2 _))

/-- The intervals of the ends lead into and out of the sides of their marks. -/
theorem pointsToSide_interval (i : EndInterval S T) {a : P.Arc} {b : Bool} {e s : Icc (0 : ℝ) 1}
    {r : ℝ} (hr : (e : ℝ) + r ∈ Icc (0 : ℝ) 1) (hr0 : r ≠ 0)
    (h : P.freeCollar i (halfLineMk 0, e) = P.surface.intervalEnd (a, b) s) :
    PointsToSide G.disorientation (G.interval i e) (r • curveVelocity (G.interval i) e) b := by
  obtain ⟨φ, hφ, hpos, hD⟩ := G.exists_height a b s
  have hx : G.glue (P.surface.intervalEnd (a, b) s) = G.interval i e := by
    rw [interval, projIcc_val, h]
  rw [hx] at hφ
  rw [← h] at hpos hD
  have hf := P.isLocalDiffeomorph_freeCollar i (halfLineMk 0, e)
  have hφ' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (G.interval i e) :=
    hφ.contMDiffAt.mdifferentiableAt (by simp)
  have hd : MDifferentiableAt quarterPlane 𝓘(ℝ, ℝ) (fun x => (if b then 1 else -1) * φ (G.glue x))
      (P.freeCollar i (halfLineMk 0, e)) := by
    refine mdifferentiableAt_const.mul (MDifferentiableAt.comp (g := φ) _ ?_
      (G.contMDiff_glue.mdifferentiableAt (by simp)))
    rwa [h, hx]
  have key := fderivWithin_strip_pos
    (F := fun p => (if b then 1 else -1) * φ (G.glue (P.freeCollar i p))) hr hr0
    (hd.comp _ (hf.mdifferentiableAt (by simp))) (fun h0 => hD ?_) ?_
    (hf.contMDiffAt.continuousAt.eventually hpos)
  · refine ⟨hφ.mem_seam, ?_⟩
    rw [hφ.fringe_eq]
    let V : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (G.interval i) (Icc 0 1) e
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ (G.interval i e)
    refine (?_ : 0 < L (if b then r • V 1 else -(r • V 1)))
    have h1 : HasFDerivWithinAt (φ ∘ G.interval i) (L ∘L V) (Icc 0 1) e :=
      (hφ'.hasMFDerivAt.comp_hasMFDerivWithinAt _ ((G.contMDiffOn_interval i _
        e.2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).hasFDerivWithinAt
    have h2 := (h1.const_mul (if b then 1 else -1)).fderivWithin (uniqueDiffOn_Icc one_pos _ e.2)
    have h3 : 0 < (if b then 1 else -1) * L (V r) := key.trans_eq (DFunLike.congr_fun h2 r)
    have h4 : V r = r • V 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h4] at h3
    cases b
    · simpa using h3
    · simpa using h3
  · have h1 := (mfderiv_comp _ hd (hf.mdifferentiableAt (by simp))).symm.trans h0
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := (hf.bijective_mfderiv (by simp)).2 v
    exact DFunLike.congr_fun h1 w
  · have h1 : ContinuousAt (fun q => G.glue (P.freeCollar i (q, e))) (halfLineMk 0) :=
      (G.contMDiff_glue.continuous.comp
        ((P.isLocalDiffeomorph_freeCollar i).contMDiff.continuous.comp
          (Continuous.prodMk_left e))).continuousAt
    have h2 := h1.eventually (p := fun y => φ y = 0 ↔ y ∈ G.disorientation.seam) (by
      simpa only [h, hx] using hφ.eq_zero_iff)
    refine h2.mono fun q hq => mul_eq_zero_of_right _ (hq.2 ((G.glue_freeCollar_mem_iff i _).2 ?_))
    exact (P.exists_intervalEnd_eq_iff i (halfLineMk 0, e)).1 ⟨(a, b), s, h.symm⟩

theorem pointsToSide_start (i : EndInterval S T) : PointsToSide G.disorientation (G.interval i 0)
    (curveVelocity (G.interval i) 0) i.start.2 := by
  have h := G.pointsToSide_interval i (e := 0) (r := 1) (by simp) one_ne_zero
    (P.freeCollar_start i (P.endMark.symm i.start.1) (P.endMark.apply_symm_apply _))
  rwa [one_smul] at h

theorem pointsToSide_finish (i : EndInterval S T) : PointsToSide G.disorientation (G.interval i 1)
    (-curveVelocity (G.interval i) 1) i.finish.2 := by
  have h := G.pointsToSide_interval i (e := 1) (r := -1) (by simp) (neg_ne_zero.2 one_ne_zero)
    (P.freeCollar_finish i (P.endMark.symm i.finish.1) (P.endMark.apply_symm_apply _))
  rwa [neg_one_smul] at h

variable (dots : ConnectedComponents (G.disorientation.seamᶜ : Set G.carrier) → ℕ)

/-- The **smooth disoriented surface glued from a pattern**, with dots. -/
def cobordism : SmoothCobordism S T where
  carrier := G.carrier
  disorientation := G.disorientation
  dots := dots
  mark := G.mark
  circle := G.circle
  interval := G.interval
  contMDiff_circle := G.contMDiff_circle
  contMDiffOn_interval := G.contMDiffOn_interval
  interval_zero := G.interval_zero
  interval_one := G.interval_one
  bijOn_boundary := G.bijOn_boundary
  directedAlong_circle := G.directedAlong_circle
  directedAlong_interval := G.directedAlong_interval
  pointsToSide_start := G.pointsToSide_start
  pointsToSide_finish := G.pointsToSide_finish

/-- Near a side of a seam the functions that define the seam have one sign. -/
theorem eventually_pos_iff {Q : Type*} [TopologicalSpace Q]
    {g : EuclideanHalfSpace 1 × Q → P.surface.carrier} (hg : IsOpenMap g) {z : Q} {b : Bool}
    {φ ψ : G.carrier → ℝ}
    (hφ : IsDefiningFunction G.disorientation φ (G.glue (g (halfLineMk 0, z))))
    (hψ : IsDefiningFunction G.disorientation ψ (G.glue (g (halfLineMk 0, z))))
    (h : ∀ᶠ p in 𝓝 (halfLineMk 0, z),
      φ (G.glue (g p)) = if b then halfLineCoord p.1 else -halfLineCoord p.1) :
    ∀ᶠ x in 𝓝 (g (halfLineMk 0, z)),
      G.glue x ∉ G.disorientation.seam → (0 < ψ (G.glue x) ↔ b = true) := by
  have h1 : ∀ᶠ x in 𝓝 (g (halfLineMk 0, z)), if b then 0 ≤ φ (G.glue x) else φ (G.glue x) ≤ 0 := by
    refine hg.nhds_le _ (h.mono fun p hp => ?_)
    have := halfLineCoord_nonneg p.1
    cases b <;> simpa [hp] using this
  have h2 := G.contMDiff_glue.continuous.continuousAt.eventually
    ((SmoothCobordism.eventually_pos_iff (M := G.cobordism 0) hφ hψ).and hφ.eq_zero_iff)
  filter_upwards [h1, h2] with x hx1 hx2 hx
  have h0 : φ (G.glue x) ≠ 0 := fun h0 => hx (hx2.2.1 h0)
  rw [← hx2.1]
  cases b
  · exact iff_of_false (not_lt.2 (by simpa using hx1)) (by simp)
  · exact iff_of_true (lt_of_le_of_ne (by simpa using hx1) h0.symm) rfl

/-- The pattern is the **surface cut open**. -/
def cut : (G.cobordism dots).Cut where
  Arc := P.Arc
  Loop := P.Loop
  surface := P.surface
  glue := G.glue
  continuous_glue := G.contMDiff_glue.continuous
  surjective_glue := G.surjective_glue
  glue_arc := G.glue_arc
  glue_loop := G.glue_loop
  eq_or_of_glue_eq := G.eq_or_of_glue_eq
  glue_mem_seam_iff := G.glue_mem_seam_iff
  isLocalDiffeomorphAt_glue := G.isLocalDiffeomorphAt_glue
  orient_glue := G.orient_glue
  side_arc a b s φ hφ := by
    obtain ⟨ψ, hψ, h⟩ := G.exists_height_arc a b s
    exact G.eventually_pos_iff
      (P.surface.isLocalDiffeomorph_intervalCollar _).isLocalHomeomorph.isOpenMap hψ hφ h
  side_loop l b z φ hφ := by
    obtain ⟨ψ, hψ, h⟩ := G.exists_height_loop l b z
    exact G.eventually_pos_iff
      (P.surface.isLocalDiffeomorph_circleCollar _).isLocalHomeomorph.isOpenMap hψ hφ h
  start a := P.endMark (a, true)
  finish a := P.endMark (a, false)
  glue_start a b := by
    rw [glue_intervalEnd_bool]
    show _ = G.mark _
    rw [mark, P.endMark.symm_apply_apply]
    rfl
  glue_finish a b := by
    rw [glue_intervalEnd_bool]
    show _ = G.mark _
    rw [mark, P.endMark.symm_apply_apply]
    rfl
  isEntry_start a := P.isEntry_endMark (a, true)
  isEntry_finish a := P.isEntry_endMark (a, false)
  glue_circle c z := by
    show _ = G.circle _ _
    rw [circle]
    split_ifs <;> simp
  freeCollar := P.freeCollar
  isLocalDiffeomorph_freeCollar := P.isLocalDiffeomorph_freeCollar
  injective_freeCollar := P.injective_freeCollar
  disjoint_freeCollar := P.disjoint_freeCollar
  glue_freeCollar_zero i s := by
    show _ = G.interval i s
    rw [interval, projIcc_val]
  glue_freeCollar_mem_seam_iff := G.glue_freeCollar_mem_iff

end Pattern.Gluing

end ClarkMorrisonWalker
