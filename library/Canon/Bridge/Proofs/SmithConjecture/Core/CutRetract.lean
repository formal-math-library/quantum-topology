/-
A neighbourhood of the two bands of a cut retracted onto a component of the cut surface.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.CutPush
import Canon.Bridge.Proofs.SmithConjecture.Core.CutSurface
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCircleMap

/-!
# Retractions onto a component of the cut surface

In the exterior of a cut a narrow part of the two bands lies below the level one half of a
collar of the cut surface, so it retracts onto that surface.  Inside the band of the disc the two
caps are coned to their centres, which a path joins in the component; so the whole neighbourhood
retracts onto each component.  Nothing is asked of the axis here.

## Main results

* `SmithConjecture.IsCutData.exists_near_retraction`: the retraction in the exterior.
* `SmithConjecture.IsCutData.exists_component_retraction`: the retraction onto a component.
-/

open Set Function Topology Geometry
open scoped Classical

noncomputable section

namespace SmithConjecture

open Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {g : E ≃L[ℝ] E} {p : ℕ} {P : E → ℝ} {S : Set E} {η r t : ℝ}
  {K₂ L₂ : SimplicialComplex ℝ E} {h : E → ℝ} {j : (Fin 2 → ℝ) → E} {q : E} {η₂ r₂ : ℝ}

namespace IsCutData

variable (hC : IsCutData K g p P S η r t K₂ L₂ h j q η₂ r₂)
include hC

/-- The cut surface is a union of cells of the complex which has the bands as unions of cells. -/
theorem exists_isCellUnion_cutSurface :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      IsCellUnion L (outerPart L₂ h η₂ r₂ (j '' plBall 2)) ∧
      IsCellUnion L (cutSurface K P S η t L₂ h j η₂ r₂) := by
  obtain ⟨L, hL, hsub, -, hQ, hW⟩ := hC.exists_cells
  exact ⟨L, hL, hW, hW.inter ((hC.isCellUnion_rim.of_isSubdivision hsub).union hQ)⟩

/-- **The retraction in the exterior.** Narrow enough bands retract, outside the open band of the
disc, onto the cut surface. -/
theorem exists_near_retraction :
    ∃ (r₃ δ₂ : ℝ) (π : E → E), r₂ < r₃ ∧ r₃ < η₂ ∧ 0 < δ₂ ∧ δ₂ < r ∧ r + δ₂ < η ∧
      ContinuousOn π ((sideBand K P η t δ₂ S L₂.space ∪
        closedBand L₂ h η₂ r₃ (j '' plBall 2)) ∩ outerPart L₂ h η₂ r₂ (j '' plBall 2)) ∧
      MapsTo π ((sideBand K P η t δ₂ S L₂.space ∪
        closedBand L₂ h η₂ r₃ (j '' plBall 2)) ∩ outerPart L₂ h η₂ r₂ (j '' plBall 2))
        (cutSurface K P S η t L₂ h j η₂ r₂) ∧
      EqOn π id (cutSurface K P S η t L₂ h j η₂ r₂) := by
  set D := j '' plBall 2
  set W₂ := outerPart L₂ h η₂ r₂ D
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  obtain ⟨L, hL, hW, -⟩ := hC.exists_isCellUnion_cutSurface
  obtain ⟨K₁, hK₁, hK₁s, -⟩ := exists_subcomplex_space hL hW.subset hW.convexHull_subset
  obtain ⟨K₃, hsub, hB⟩ := exists_subdivision_isBoundaryPart hK₁
    (show IsPLManifoldSet 3 K₁.space from hK₁s.symm ▸ hC.exterior_manifold)
    (show Z ⊆ plBoundary 3 K₁.space from hK₁s.symm ▸ hC.cutSurface_subset_plBoundary)
    hC.isCompact_cutSurface (hK₁s.symm ▸ hC.exists_isOpen_cutSurface)
  have hs₃ : K₃.space = W₂ := hsub.space_eq.trans hK₁s
  set k₃ := vertexMap K₃ (offPartValue Z)
  set C₀ := W₂ ∩ k₃ ⁻¹' Ici (1 / 2)
  have hW₂c : IsCompact W₂ := hW.isCompact hL
  have hC₀ : IsCompact C₀ := hW₂c.of_isClosed_subset
    ((hs₃ ▸ (isPiecewiseAffineOn_vertexMap hB.finite _).1 :
      ContinuousOn k₃ W₂).preimage_isClosed_of_isClosed hW₂c.isClosed isClosed_Ici)
    inter_subset_left
  have hC₀Z : ∀ y ∈ C₀, y ∉ Z := fun y hy hyZ ↦ by
    have h1 : (1 : ℝ) / 2 ≤ k₃ y := hy.2
    rw [show k₃ y = -(1 / 2) from
      (hB.vertexMap_eq_iff (hs₃.superset hy.1)).2 hyZ] at h1
    norm_num at h1
  -- the width of the band of the disc
  obtain ⟨r₃, hr₃, hr₃η, hr₃'⟩ : ∃ r₃, r₂ < r₃ ∧ r₃ < η₂ ∧
      ∀ y ∈ C₀, y ∉ closedBand L₂ h η₂ r₃ D := by
    obtain ⟨m, hm, hmη⟩ := exists_between hC.lt₂
    set N := C₀ ∩ closedBand L₂ h η₂ m D
    have hN : IsCompact N := hC₀.inter_right (isCompact_closedBand hC.finite₂ hC.le_abs₂
      (fun _ hy ↦ hC.mem_level₂ hy) hC.isCompact_disc hmη).isClosed
    rcases N.eq_empty_or_nonempty with he | hne
    · exact ⟨m, hm, hmη, fun y hy hyQ ↦ he.subset ⟨hy, hyQ⟩⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hN.exists_isMinOn hne
      (((isPiecewiseAffineOn_vertexMap hC.finite₂ h).1.mono fun y hy ↦ hy.2.1.1).abs)
    have hlt : r₂ < |vertexMap L₂ h y₀| := by
      by_contra! hle
      exact hC₀Z y₀ hy₀.1 ⟨hy₀.1.1, .inr ⟨hy₀.2.1, hle⟩⟩
    obtain ⟨r₃, h₁, h₂⟩ := exists_between (lt_min hm hlt)
    have h₂' : r₃ < m := h₂.trans_le (min_le_left _ _)
    refine ⟨r₃, h₁, h₂'.trans hmη, fun y hy hyQ ↦ ?_⟩
    exact ((h₂.trans_le (min_le_right _ _)).trans_le (hmin ⟨hy, hyQ.1, hyQ.2.trans h₂'.le⟩)).not_ge
      hyQ.2
  -- the width of the side band
  obtain ⟨δ₂, hδ₂, hδr, hδη, hδ₂'⟩ : ∃ δ₂, 0 < δ₂ ∧ δ₂ < r ∧ r + δ₂ < η ∧
      ∀ y ∈ C₀, y ∉ sideBand K P η t δ₂ S L₂.space := by
    obtain ⟨m, hm0, hm⟩ := exists_between (lt_min hC.pos (sub_pos.2 hC.lt) : 0 < min r (η - r))
    have hmr : m < r := hm.trans_le (min_le_left _ _)
    have hmη : r + m < η := by linarith [hm.trans_le (min_le_right r (η - r))]
    set N := C₀ ∩ sideBand K P η t m S L₂.space
    have hN : IsCompact N := hC₀.inter_right (hC.isCompact_sideBand hmη).isClosed
    rcases N.eq_empty_or_nonempty with he | hne
    · exact ⟨m, hm0, hmr, hmη, fun y hy hyS ↦ he.subset ⟨hy, hyS⟩⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hN.exists_isMinOn hne
      ((((isPiecewiseAffineOn_vertexMap hC.surface.polyhedron.finite P).1.mono
        fun y hy ↦ hy.2.2.1.1).sub continuousOn_const).abs)
    have hlt : 0 < |vertexMap K P y₀ - t| := abs_pos.2 fun e ↦
      hC₀Z y₀ hy₀.1 ⟨hy₀.1.1, .inl ⟨hy₀.2.2.1, sub_eq_zero.1 e⟩⟩
    obtain ⟨δ₂, h₁, h₂⟩ := exists_between (lt_min hm0 hlt)
    have h₂' : δ₂ < m := h₂.trans_le (min_le_left _ _)
    refine ⟨δ₂, h₁, h₂'.trans hmr, by linarith, fun y hy hyS ↦ ?_⟩
    exact ((h₂.trans_le (min_le_right _ _)).trans_le
      (hmin ⟨hy, hyS.1, hyS.2.1, hyS.2.2.trans h₂'.le⟩)).not_ge hyS.2.2
  have hlt : ∀ y ∈ (sideBand K P η t δ₂ S L₂.space ∪ closedBand L₂ h η₂ r₃ D) ∩ W₂,
      y ∈ K₃.space ∧ k₃ y < 1 / 2 := fun y hy ↦ ⟨hs₃.superset hy.2,
    not_le.1 fun hle ↦ hy.1.elim (hδ₂' y ⟨hy.2, hle⟩) (hr₃' y ⟨hy.2, hle⟩)⟩
  exact ⟨r₃, δ₂, towardPart K₃ Z, hr₃, hr₃η, hδ₂, hδr, hδη, hB.continuousOn_towardPart.mono hlt,
    fun y hy ↦ (hB.towardPart_spec (hlt y hy).1 (hlt y hy).2).1,
    fun y hy ↦ hB.towardPart_eq_self hy⟩

/-- A component of the cut surface is path connected. -/
theorem isPathConnected_component {b : E} (hb : b ∈ cutSurface K P S η t L₂ h j η₂ r₂) :
    IsPathConnected (connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b) := by
  obtain ⟨L, hL, -, hZ⟩ := hC.exists_isCellUnion_cutSurface
  set C := connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b
  have hCc : IsCellUnion L C := hZ.connectedComponentIn b
  set T := hL.toFinset.filter fun s : Finset E ↦ convexHull ℝ (s : Set E) ⊆ C
  have hT : ⋃ s ∈ T, convexHull ℝ (s : Set E) = C := by
    refine Set.Subset.antisymm (iUnion₂_subset fun s hs ↦ (Finset.mem_filter.1 hs).2) fun x hx ↦ ?_
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace L (hCc.subset hx)
    exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2
      ⟨hL.mem_toFinset.2 hs, hCc.convexHull_subset s hs ⟨x, hxs, hx⟩⟩,
      openFace_subset_convexHull s hxs⟩
  have : LocallyPathConnectedSpace C := hT ▸ locallyPathConnectedSpace_biUnion_convexHull T
  have : ConnectedSpace C := Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 hb)
  exact isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_iff_connectedSpace.2 ‹_›)

/-- **The retraction onto a component.** With the retraction in the exterior, the two bands
retract onto each component of the cut surface which is open in it. -/
theorem exists_component_retraction {r₃ δ₂ : ℝ} {π : E → E} (hr₃ : r₂ < r₃) (hr₃η : r₃ < η₂)
    (hδη : r + δ₂ < η)
    (hπ : ContinuousOn π ((sideBand K P η t δ₂ S L₂.space ∪
      closedBand L₂ h η₂ r₃ (j '' plBall 2)) ∩ outerPart L₂ h η₂ r₂ (j '' plBall 2)))
    (hπm : MapsTo π ((sideBand K P η t δ₂ S L₂.space ∪
      closedBand L₂ h η₂ r₃ (j '' plBall 2)) ∩ outerPart L₂ h η₂ r₂ (j '' plBall 2))
      (cutSurface K P S η t L₂ h j η₂ r₂))
    (hπid : EqOn π id (cutSurface K P S η t L₂ h j η₂ r₂)) {b : E}
    (hb : b ∈ cutSurface K P S η t L₂ h j η₂ r₂)
    (hbo : ∃ U, IsOpen U ∧ connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b =
      U ∩ cutSurface K P S η t L₂ h j η₂ r₂) :
    ∃ G : E → E,
      ContinuousOn G (sideBand K P η t δ₂ S L₂.space ∪ closedBand L₂ h η₂ r₃ (j '' plBall 2)) ∧
      MapsTo G (sideBand K P η t δ₂ S L₂.space ∪ closedBand L₂ h η₂ r₃ (j '' plBall 2))
        (connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b) ∧
      ∀ y ∈ sideBand K P η t δ₂ S L₂.space ∪ closedBand L₂ h η₂ r₃ (j '' plBall 2),
        y ∈ connectedComponentIn (cutSurface K P S η t L₂ h j η₂ r₂) b → G y = y := by
  set D := j '' plBall 2
  set W₂ := outerPart L₂ h η₂ r₂ D
  set Z := cutSurface K P S η t L₂ h j η₂ r₂
  set C := connectedComponentIn Z b
  set Q := closedBand L₂ h η₂ r₂ D
  set U := sideBand K P η t δ₂ S L₂.space ∪ closedBand L₂ h η₂ r₃ D
  set k₂ := vertexMap L₂ h
  have hr₂ := hC.pos₂
  -- the surface onto the component
  let pj : E → E := fun x ↦ if x ∈ C then x else b
  have hbC : b ∈ C := mem_connectedComponentIn hb
  have hpjm : ∀ x, pj x ∈ C := fun x ↦ by
    by_cases hx : x ∈ C <;> simp [pj, hx, hbC]
  have hpjc : ContinuousOn pj Z := by
    obtain ⟨V, hV, hVeq⟩ := hbo
    obtain ⟨L, hL, -, hZc⟩ := hC.exists_isCellUnion_cutSurface
    have hCsub : C ⊆ Z := connectedComponentIn_subset _ _
    rw [← union_sdiff_cancel hCsub]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((hZc.connectedComponentIn b).isCompact hL).isClosed
      ?_
    · exact continuousOn_id.congr fun x hx ↦ if_pos hx
    · exact continuousOn_const.congr fun x hx ↦ if_neg hx.2
    · rw [show Z \ C = Z \ V from Set.ext fun x ↦ ⟨fun hx ↦ ⟨hx.1, fun hxV ↦
        hx.2 (hVeq.superset ⟨hxV, hx.1⟩)⟩, fun hx ↦ ⟨hx.1, fun hxC ↦ hx.2 (hVeq.subset hxC).1⟩⟩]
      exact hC.isCompact_cutSurface.isClosed.sdiff hV
  -- the inner band
  have hjc := hC.disc.isPiecewiseAffineOn.1
  set inv := Function.invFunOn j (plBall 2)
  have hinvc : ContinuousOn inv D :=
    Canon.continuousOn_invFunOn (isCompact_plBall 2) hjc hC.disc.injOn
  have hinvm : ∀ z ∈ D, inv z ∈ plBall 2 ∧ j (inv z) = z := fun z hz ↦
    ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  obtain ⟨c, hcb, hjq⟩ := hC.centre_spec.1
  let coord : E → Fin 2 → ℝ := fun y ↦ inv (levelFlow L₂ h y 0)
  have hcoord : ∀ y ∈ Q, coord y ∈ plBall 2 := fun y hy ↦ (hinvm _ hy.1.2.2).1
  have hcoordc : ContinuousOn coord Q := hinvc.comp
    ((continuousOn_levelFlow hC.le_abs₂ hC.finite₂).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun y hy ↦ ⟨⟨hy.1.1, hy.1.2.1⟩, trivial⟩) fun y hy ↦ hy.1.2.2
  -- a cap coned to its centre
  let cone : ℝ → E → E := fun s y ↦
    levelFlow L₂ h (j ((1 - (2 * k₂ y / s - 1)) • c + (2 * k₂ y / s - 1) • coord y)) s
  have hfrac : ∀ {s : ℝ}, (s = r₂ ∨ s = -r₂) → ∀ y ∈ Q, 1 / 2 ≤ k₂ y / s →
      (1 - (2 * k₂ y / s - 1)) • c + (2 * k₂ y / s - 1) • coord y ∈ plBall 2 := by
    intro s hs y hy hys
    have hle : k₂ y / s ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rw [abs_div, abs_rimLevel hr₂ hs, div_le_one hr₂]
      exact hy.2
    refine convex_plBall 2 hcb (hcoord y hy) ?_ ?_ (by ring) <;> rw [mul_div_assoc] <;> linarith
  have hcap : ∀ {s : ℝ}, (s = r₂ ∨ s = -r₂) → ∀ w ∈ plBall 2, levelFlow L₂ h (j w) s ∈ Z := by
    intro s hs w hw
    have h' := hC.levelFlow_mem_disc_band (s := s)
      (abs_rimLevel hr₂ hs ▸ hC.lt₂) (mem_image_of_mem j hw)
    exact hC.cap_subset hs ⟨h'.1, h'.2.1⟩
  have hconec : ∀ {s : ℝ}, (s = r₂ ∨ s = -r₂) →
      ContinuousOn (fun y ↦ pj (cone s y)) (Q ∩ {y | 1 / 2 ≤ k₂ y / s}) := by
    intro s hs
    refine hpjc.comp ?_ fun y hy ↦ hcap hs _ (hfrac hs y hy.1 hy.2)
    have hk : ContinuousOn (fun y ↦ 2 * k₂ y / s - 1) (Q ∩ {y | 1 / 2 ≤ k₂ y / s}) :=
      ((continuousOn_const.mul ((isPiecewiseAffineOn_vertexMap hC.finite₂ h).1.mono
        fun y hy ↦ hy.1.1.1)).div_const s).sub continuousOn_const
    refine ContinuousOn.comp (g := fun z ↦ levelFlow L₂ h (j z) s) ?_
      (((continuousOn_const.sub hk).smul continuousOn_const).add
        (hk.smul (hcoordc.mono inter_subset_left))) fun y hy ↦ hfrac hs y hy.1 hy.2
    exact (continuousOn_levelFlow_level hC.finite₂ hC.le_abs₂
      (fun _ hy ↦ hC.mem_level₂ hy) hC.eta₂_pos).comp hjc (mapsTo_image j _)
  obtain ⟨ξ, hξ⟩ := (hC.isPathConnected_component hb).joinedIn
    (pj (levelFlow L₂ h q (-r₂))) (hpjm _) (pj (levelFlow L₂ h q r₂)) (hpjm _)
  let inner : E → E := fun y ↦
    if 1 / 2 ≤ k₂ y / r₂ then pj (cone r₂ y)
    else if 1 / 2 ≤ k₂ y / -r₂ then pj (cone (-r₂) y)
    else ξ.extend (k₂ y / r₂ + 1 / 2)
  have hneg : ∀ y, k₂ y / -r₂ = -(k₂ y / r₂) := fun y ↦ div_neg _
  have hcentre : ∀ s y, k₂ y / s = 1 / 2 → pj (cone s y) = pj (levelFlow L₂ h q s) := fun s y e ↦ by
    have : 2 * k₂ y / s - 1 = 0 := by rw [mul_div_assoc, e]; norm_num
    simp only [cone, this, sub_zero, one_smul, zero_smul, add_zero, hjq]
  have hk₂c : ContinuousOn k₂ Q :=
    (isPiecewiseAffineOn_vertexMap hC.finite₂ h).1.mono fun y hy ↦ hy.1.1
  have hQc : IsClosed Q := (isCompact_closedBand hC.finite₂ hC.le_abs₂
    (fun _ hy ↦ hC.mem_level₂ hy) hC.isCompact_disc hC.lt₂).isClosed
  have hinner : ContinuousOn inner Q := by
    have hmid : ContinuousOn inner (Q ∩ {y | |k₂ y / r₂| ≤ 1 / 2}) := by
      refine (ξ.continuous_extend.comp_continuousOn
        (((hk₂c.mono inter_subset_left).div_const r₂).add
          (continuousOn_const (c := (1 : ℝ) / 2)))).congr fun y hy ↦ ?_
      obtain ⟨h₁, h₂⟩ := abs_le.1 (show |k₂ y / r₂| ≤ 1 / 2 from hy.2)
      show inner y = ξ.extend (k₂ y / r₂ + 1 / 2)
      simp only [inner]
      split_ifs with ha hb'
      · have e : k₂ y / r₂ = 1 / 2 := le_antisymm h₂ ha
        rw [hcentre _ _ e, e]
        norm_num
      · rw [hcentre _ _ (le_antisymm (by rw [hneg]; linarith) hb'),
          show k₂ y / r₂ = -(1 / 2) by rw [hneg] at hb'; linarith]
        norm_num
      · rfl
    have hclosed : ∀ {f : E → ℝ}, ContinuousOn f Q → ∀ {I : Set ℝ}, IsClosed I →
        IsClosed (Q ∩ f ⁻¹' I) := fun hf _ hI ↦ hf.preimage_isClosed_of_isClosed hQc hI
    have hsplit : Q = Q ∩ {y | |k₂ y / r₂| ≤ 1 / 2} ∪
        (Q ∩ {y | 1 / 2 ≤ k₂ y / r₂} ∪ Q ∩ {y | 1 / 2 ≤ k₂ y / -r₂}) := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left, eq_comm, inter_eq_left]
      intro y _
      rcases le_total (k₂ y / r₂) (1 / 2) with h₁ | h₁
      · rcases le_total (-(1 / 2)) (k₂ y / r₂) with h₂ | h₂
        · exact .inl (abs_le.2 ⟨h₂, h₁⟩)
        · exact .inr (.inr (show 1 / 2 ≤ k₂ y / -r₂ by rw [hneg]; linarith))
      · exact .inr (.inl h₁)
    have hc₁ := hclosed (hk₂c.div_const r₂).abs (isClosed_Iic (a := (1 : ℝ) / 2))
    have hc₂ := hclosed (hk₂c.div_const r₂) (isClosed_Ici (a := (1 : ℝ) / 2))
    have hc₃ := hclosed (hk₂c.div_const (-r₂)) (isClosed_Ici (a := (1 : ℝ) / 2))
    rw [hsplit]
    refine hmid.union_of_isClosed (ContinuousOn.union_of_isClosed
      ((hconec (.inl rfl)).congr fun y hy ↦ if_pos hy.2)
      ((hconec (.inr rfl)).congr fun y hy ↦ ?_) hc₂ hc₃) hc₁ (hc₂.union hc₃)
    have hy' : 1 / 2 ≤ k₂ y / -r₂ := hy.2
    show inner y = _
    simp only [inner]
    rw [if_neg, if_pos hy']
    rw [hneg] at hy'
    linarith
  have hinnerm : ∀ y, inner y ∈ C := fun y ↦ by
    simp only [inner]
    split_ifs
    · exact hpjm _
    · exact hpjm _
    · exact hξ _
  -- on a cap the cone is the identity
  have hcapid : ∀ y ∈ Q, y ∈ W₂ → inner y = pj (π y) := by
    intro y hy hyW
    have hyZ : y ∈ Z := ⟨hyW, .inr hy⟩
    have he : |k₂ y| = r₂ := hy.2.antisymm (not_lt.1 fun hlt ↦ hyW.2 ⟨hy.1, hlt⟩)
    have hid : ∀ s, k₂ y = s → s ≠ 0 → pj (cone s y) = pj y := fun s hs hs0 ↦ by
      have : 2 * k₂ y / s - 1 = 1 := by rw [hs, mul_div_assoc, div_self hs0]; norm_num
      simp only [cone, this, sub_self, zero_smul, zero_add, one_smul]
      rw [(hinvm _ hy.1.2.2).2, ← hs, levelFlow_zero_levelFlow hC.le_abs₂ hy.1]
    rw [hπid hyZ, id]
    simp only [inner]
    rcases (abs_eq hr₂.le).1 he with e | e
    · rw [if_pos (by rw [e, div_self hr₂.ne']; norm_num)]
      exact hid _ e hr₂.ne'
    · rw [if_neg (by rw [e, neg_div, div_self hr₂.ne']; norm_num),
        if_pos (by rw [e, neg_div_neg_eq, div_self hr₂.ne']; norm_num)]
      exact hid _ e (by linarith)
  -- the two parts
  let G : E → E := fun y ↦ if y ∈ W₂ then pj (π y) else inner y
  have hQU : Q ⊆ U := fun y hy ↦ .inr ⟨hy.1, hy.2.trans hr₃.le⟩
  have hU : U = (U ∩ W₂) ∪ Q := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (union_subset inter_subset_left hQU)
    by_cases hyW : y ∈ W₂
    · exact .inl ⟨hy, hyW⟩
    · have hyL : y ∈ L₂.space := hy.elim (fun h' ↦ h'.1) fun h' ↦ h'.1.1
      obtain ⟨h₁, h₂⟩ := not_not.1 fun hn ↦ hyW ⟨hyL, hn⟩
      exact .inr ⟨h₁, h₂.le⟩
  have hUc : IsClosed U := (hC.isCompact_sideBand hδη).isClosed.union
    (isCompact_closedBand hC.finite₂ hC.le_abs₂ (fun _ hy ↦ hC.mem_level₂ hy) hC.isCompact_disc
      hr₃η).isClosed
  refine ⟨G, ?_, fun y _ ↦ ?_, fun y hy hyC ↦ ?_⟩
  · rw [hU]
    obtain ⟨L, hL, hW, -⟩ := hC.exists_isCellUnion_cutSurface
    refine ContinuousOn.union_of_isClosed ((hpjc.comp hπ hπm).congr fun y hy ↦ if_pos hy.2)
      (hinner.congr fun y hy ↦ ?_) (hUc.inter (hW.isCompact hL).isClosed) hQc
    simp only [G]
    split_ifs with hyW
    · exact (hcapid y hy hyW).symm
    · rfl
  · simp only [G]
    split_ifs
    exacts [hpjm _, hinnerm y]
  · have hyZ : y ∈ Z := connectedComponentIn_subset _ _ hyC
    simp only [G, hπid hyZ, id, pj, if_pos hyC]
    exact if_pos hyZ.1

end IsCutData

end SmithConjecture
