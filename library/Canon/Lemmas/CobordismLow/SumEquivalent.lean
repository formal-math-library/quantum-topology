import Canon.CobordismLow.Framed.DisjointUnion
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Equivalences of disjoint unions of framed surfaces

Framed diffeomorphisms up to isotopy of the two summands of a disjoint union act on the two tagged
copies separately and combine to one of the union.

## Main statements

* `CobordismLow.FramedSurface.IsEquivalent.disjUnion`: disjoint unions of equivalent framed
  surfaces are equivalent.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {α β : Type*}

/-- A map given by `f` on the first tagged copy and by `f'` on the second. -/
def tagCases (f f' : SurfaceSpace → β) (q : SurfaceSpace) : β :=
  open scoped Classical in
  if firstCoord q.2.2 < 1 / 2 then f (surfaceUntag q) else f' (surfaceUntag q)

/-- The combined map on the first tagged copy. -/
theorem tagCases_left (f f' : SurfaceSpace → β) (p : SurfaceSpace) :
    tagCases f f' (surfaceTag 0 p) = f p := by
  have h : firstCoord (surfaceTag 0 p).2.2 < 1 / 2 := by
    rw [show (surfaceTag 0 p).2.2 = pointTag 0 p.2.2 from rfl, firstCoord_pointTag]
    norm_num
  rw [tagCases, if_pos h, surfaceUntag_surfaceTag]

/-- The combined map on the second tagged copy. -/
theorem tagCases_right (f f' : SurfaceSpace → β) (p : SurfaceSpace) :
    tagCases f f' (surfaceTag 1 p) = f' p := by
  have h : ¬firstCoord (surfaceTag 1 p).2.2 < 1 / 2 := by
    rw [show (surfaceTag 1 p).2.2 = pointTag 1 p.2.2 from rfl, firstCoord_pointTag]
    norm_num
  rw [tagCases, if_neg h, surfaceUntag_surfaceTag]

variable {S S' T T' : FramedSurface}

/-- Near each point of a disjoint union the union is one of its tagged copies: for `b` the tag of
that copy, there is an open set in which the points of the union are the `b`-tagged points of the
summand, every combined map is the map of that summand, and the framing is the moved one. -/
theorem exists_isOpen_disjUnion {q : SurfaceSpace} (hq : q ∈ (S.disjUnion T).carrier) :
    (∃ U, IsOpen U ∧ q ∈ U ∧ (S.disjUnion T).carrier ∩ U = surfaceTag 0 '' S.carrier) ∨
      ∃ U, IsOpen U ∧ q ∈ U ∧ (S.disjUnion T).carrier ∩ U = surfaceTag 1 '' T.carrier := by
  have hc : Continuous fun x : SurfaceSpace ↦ firstCoord x.2.2 :=
    firstCoord.continuous.comp (continuous_snd.comp continuous_snd)
  have h : ∀ (b : ℝ) (p : SurfaceSpace), firstCoord (surfaceTag b p).2.2 = b :=
    fun b p ↦ firstCoord_pointTag b _
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · refine Or.inl ⟨{x | firstCoord x.2.2 < 1 / 2}, isOpen_lt hc continuous_const,
      by norm_num [h], Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx, hx'⟩
      rcases (mem_disjUnion _ _).1 hx with hx | ⟨x, -, rfl⟩
      · exact hx
      · rw [mem_ofPred_eq, h] at hx'
        norm_num at hx'
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(mem_disjUnion _ _).2 (Or.inl ⟨x, hx, rfl⟩), by norm_num [h]⟩
  · refine Or.inr ⟨{x | 1 / 2 < firstCoord x.2.2}, isOpen_lt continuous_const hc,
      by norm_num [h], Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hx, hx'⟩
      rcases (mem_disjUnion _ _).1 hx with ⟨x, -, rfl⟩ | hx
      · rw [mem_ofPred_eq, h] at hx'
        norm_num at hx'
      · exact hx
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(mem_disjUnion _ _).2 (Or.inr ⟨x, hx, rfl⟩), by norm_num [h]⟩

/-- Forgetting the tag maps the first tagged copy of a set onto that set. -/
theorem mapsTo_surfaceUntag (b : ℝ) (A : Set SurfaceSpace) :
    MapsTo surfaceUntag (surfaceTag b '' A) A := by
  rintro _ ⟨p, hp, rfl⟩
  rwa [surfaceUntag_surfaceTag]

/-- A map combined from smooth maps of two summands is smooth on their disjoint union. -/
theorem contDiffOn_tagCases [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f f' : SurfaceSpace → β} (hf : ContDiffOn ℝ ∞ f S.carrier)
    (hf' : ContDiffOn ℝ ∞ f' T.carrier) :
    ContDiffOn ℝ ∞ (tagCases f f') (S.disjUnion T).carrier := by
  refine contDiffOn_of_locally_contDiffOn fun q hq ↦ ?_
  rcases exists_isOpen_disjUnion hq with ⟨U, hU, hqU, e⟩ | ⟨U, hU, hqU, e⟩ <;>
    refine ⟨U, hU, hqU, ?_⟩ <;> rw [e]
  · refine (hf.comp contDiff_surfaceUntag.contDiffOn (mapsTo_surfaceUntag 0 _)).congr ?_
    rintro _ ⟨p, -, rfl⟩
    simp [tagCases_left, surfaceUntag_surfaceTag]
  · refine (hf'.comp contDiff_surfaceUntag.contDiffOn (mapsTo_surfaceUntag 1 _)).congr ?_
    rintro _ ⟨p, -, rfl⟩
    simp [tagCases_right, surfaceUntag_surfaceTag]

/-- A map combined from continuous families of maps of two summands is a continuous family on
their disjoint union. -/
theorem continuousOn_tagCases [TopologicalSpace α] [TopologicalSpace β]
    {f f' : α → SurfaceSpace → β} {A : Set α}
    (hf : ContinuousOn (fun x : α × SurfaceSpace ↦ f x.1 x.2) (A ×ˢ S.carrier))
    (hf' : ContinuousOn (fun x : α × SurfaceSpace ↦ f' x.1 x.2) (A ×ˢ T.carrier)) :
    ContinuousOn (fun x : α × SurfaceSpace ↦ tagCases (f x.1) (f' x.1) x.2)
      (A ×ˢ (S.disjUnion T).carrier) := by
  refine continuousOn_of_locally_continuousOn fun x hx ↦ ?_
  have hc : Continuous fun x : α × SurfaceSpace ↦ (x.1, surfaceUntag x.2) :=
    continuous_fst.prodMk (contDiff_surfaceUntag.continuous.comp continuous_snd)
  rcases exists_isOpen_disjUnion hx.2 with ⟨U, hU, hqU, e⟩ | ⟨U, hU, hqU, e⟩ <;>
    refine ⟨univ ×ˢ U, isOpen_univ.prod hU, ⟨trivial, hqU⟩, ?_⟩ <;>
    rw [prod_inter_prod, inter_univ, e]
  · refine (hf.comp hc.continuousOn fun y hy ↦ ⟨hy.1, mapsTo_surfaceUntag 0 _ hy.2⟩).congr ?_
    rintro ⟨a, _⟩ ⟨-, p, -, rfl⟩
    simp [tagCases_left, surfaceUntag_surfaceTag]
  · refine (hf'.comp hc.continuousOn fun y hy ↦ ⟨hy.1, mapsTo_surfaceUntag 1 _ hy.2⟩).congr ?_
    rintro ⟨a, _⟩ ⟨-, p, -, rfl⟩
    simp [tagCases_right, surfaceUntag_surfaceTag]

/-- The removal of tags, as a continuous linear map. -/
def surfaceUntagL : SurfaceSpace →L[ℝ] SurfaceSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap unshiftCoords)

/-- The removal of tags is linear, so it is its own differential. -/
theorem hasFDerivAt_surfaceUntag (q : SurfaceSpace) : HasFDerivAt surfaceUntag surfaceUntagL q :=
  surfaceUntagL.hasFDerivAt

/-- Points with the two different tags differ. -/
theorem surfaceTag_one_ne_zero (p q : SurfaceSpace) : surfaceTag 1 p ≠ surfaceTag 0 q :=
  fun h ↦ one_ne_zero (α := ℝ) <| by
    simpa [surfaceTag, firstCoord_pointTag] using congrArg (fun x ↦ firstCoord x.2.2) h

/-- The linear part of the tags is undone by forgetting the tag. -/
theorem surfaceUntagL_surfaceShift (v : SurfaceSpace) : surfaceUntagL (surfaceShift v) = v :=
  Prod.ext rfl (Prod.ext rfl (unshiftCoords_shiftCoords _))

/-- The linear part of the tags takes the tangent vectors of a set to tangent vectors of each set
containing its tagged copy. -/
theorem surfaceShift_mem_span {b : ℝ} {A B : Set SurfaceSpace} (hB : surfaceTag b '' A ⊆ B)
    {p v : SurfaceSpace} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A p)) :
    surfaceShift v ∈ Submodule.span ℝ (tangentConeAt ℝ B (surfaceTag b p)) := by
  have h := Submodule.apply_mem_span_image_of_mem_span surfaceShift.toLinearMap hv
  refine Submodule.span_mono ?_ h
  rintro _ ⟨w, hw, rfl⟩
  exact tangentConeAt_mono hB
    ((hasFDerivAt_surfaceTag b p).hasFDerivWithinAt.mapsTo_tangent_cone hw)

/-- The linear part of the tags takes tangent frames to tangent frames of each set containing
the tagged copy. -/
theorem isTangentFrame_surfaceShift {d : ℕ} {b : ℝ} {A B : Set SurfaceSpace}
    (hB : surfaceTag b '' A ⊆ B) {p : SurfaceSpace} {v : Fin d → SurfaceSpace}
    (h : IsTangentFrame A p v) : IsTangentFrame B (surfaceTag b p) fun i ↦ surfaceShift (v i) := by
  refine ⟨hB ⟨p, h.1, rfl⟩, ?_, fun i ↦ surfaceShift_mem_span hB (h.2.2 i)⟩
  refine LinearIndependent.of_comp surfaceUntagL.toLinearMap ?_
  simpa [Function.comp_def, surfaceUntagL_surfaceShift] using h.2.1

/-- The differential within a disjoint union of a combined map takes a moved tangent vector of a
summand to the moved image of that vector. -/
theorem fderivWithin_tagged {A B U : Set SurfaceSpace} {f F : SurfaceSpace → SurfaceSpace}
    {b : ℝ} (hU : IsOpen U) {p : SurfaceSpace} (hp : p ∈ A) (hB : B ∩ U = surfaceTag b '' A)
    (hf : DifferentiableWithinAt ℝ f A p) (hF : ∀ x ∈ A, F (surfaceTag b x) = surfaceTag b (f x))
    {v : SurfaceSpace} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A p)) :
    fderivWithin ℝ F B (surfaceTag b p) (surfaceShift v) =
      surfaceShift (fderivWithin ℝ f A p v) := by
  have hpU : surfaceTag b p ∈ B ∩ U := hB.symm ▸ ⟨p, hp, rfl⟩
  have hf' := hf.hasFDerivWithinAt
  nth_rw 2 [show p = surfaceUntag (surfaceTag b p) from (surfaceUntag_surfaceTag b p).symm] at hf'
  have h₁ : HasFDerivWithinAt (fun x ↦ surfaceTag b (f (surfaceUntag x)))
      (surfaceShift.comp ((fderivWithin ℝ f A p).comp surfaceUntagL)) (B ∩ U) (surfaceTag b p) :=
    (hasFDerivAt_surfaceTag b _).comp_hasFDerivWithinAt _
      (hf'.comp _ (hasFDerivAt_surfaceUntag _).hasFDerivWithinAt
        (hB.symm ▸ mapsTo_surfaceUntag b A))
  have h₂ : HasFDerivWithinAt F
      (surfaceShift.comp ((fderivWithin ℝ f A p).comp surfaceUntagL)) (B ∩ U) (surfaceTag b p) := by
    refine h₁.congr (fun x hx ↦ ?_) (by simp [hF p hp, surfaceUntag_surfaceTag])
    rw [hB] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp [hF y hy, surfaceUntag_surfaceTag]
  rw [← fderivWithin_inter (hU.mem_nhds hpU.2)]
  have h := LinearMap.eqOn_span
    (f := (fderivWithin ℝ F (B ∩ U) (surfaceTag b p)).toLinearMap)
    (g := (surfaceShift.comp ((fderivWithin ℝ f A p).comp surfaceUntagL)).toLinearMap)
    (h₂.differentiableWithinAt.hasFDerivWithinAt.unique_on h₂)
    (surfaceShift_mem_span hB.superset hv)
  simpa [surfaceUntagL_surfaceShift] using h

/-- Framed diffeomorphisms up to isotopy of two summands give one of the disjoint union. -/
theorem IsFramedDiffeo.disjUnion {K K' : Set (ℝ × ℝ)} {f g f' g' : SurfaceSpace → SurfaceSpace}
    (h : IsFramedDiffeo K S S' f g) (h' : IsFramedDiffeo K' T T' f' g') :
    IsFramedDiffeo (K ∪ K') (S.disjUnion T) (S'.disjUnion T')
      (tagCases (surfaceTag 0 ∘ f) (surfaceTag 1 ∘ f'))
      (tagCases (surfaceTag 0 ∘ g) (surfaceTag 1 ∘ g')) := by
  obtain ⟨⟨hm, hm', hinv⟩, ⟨hs, hs'⟩, ⟨hfix, hfix'⟩, H, ⟨hHc, hHs, hHt, hHf⟩, hH0, hH1⟩ := h
  obtain ⟨⟨km, km', kinv⟩, ⟨ks, ks'⟩, ⟨kfix, kfix'⟩, J, ⟨hJc, hJs, hJt, hJf⟩, hJ0, hJ1⟩ := h'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨contDiffOn_tagCases ?_ ?_, contDiffOn_tagCases ?_ ?_⟩, ⟨?_, ?_⟩,
    fun τ ↦ tagCases (fun p i ↦ surfaceShift (H τ p i)) (fun p i ↦ surfaceShift (J τ p i)),
    ⟨?_, fun τ ↦ contDiffOn_tagCases ?_ ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [tagCases_left]; exact (mem_disjUnion _ _).2 (Or.inl ⟨_, hm hp, rfl⟩)
    · rw [tagCases_right]; exact (mem_disjUnion _ _).2 (Or.inr ⟨_, km hp, rfl⟩)
  · intro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [tagCases_left]; exact (mem_disjUnion _ _).2 (Or.inl ⟨_, hm' hp, rfl⟩)
    · rw [tagCases_right]; exact (mem_disjUnion _ _).2 (Or.inr ⟨_, km' hp, rfl⟩)
  · intro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp [tagCases_left, hinv.1 hp]
    · simp [tagCases_right, kinv.1 hp]
  · intro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp [tagCases_left, hinv.2 hp]
    · simp [tagCases_right, kinv.2 hp]
  · exact (contDiff_surfaceTag 0).comp_contDiffOn hs
  · exact (contDiff_surfaceTag 1).comp_contDiffOn ks
  · exact (contDiff_surfaceTag 0).comp_contDiffOn hs'
  · exact (contDiff_surfaceTag 1).comp_contDiffOn ks'
  · intro q hq hK
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp [tagCases_left, hfix p hp fun h ↦ hK (Or.inl h)]
    · simp [tagCases_right, kfix p hp fun h ↦ hK (Or.inr h)]
  · intro q hq hK
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp [tagCases_left, hfix' p hp fun h ↦ hK (Or.inl h)]
    · simp [tagCases_right, kfix' p hp fun h ↦ hK (Or.inr h)]
  · exact continuousOn_tagCases (f := fun τ p i ↦ surfaceShift (H τ p i))
      (f' := fun τ p i ↦ surfaceShift (J τ p i))
      (continuousOn_pi.2 fun i ↦
        surfaceShift.continuous.comp_continuousOn (continuousOn_pi.1 hHc i))
      (continuousOn_pi.2 fun i ↦
        surfaceShift.continuous.comp_continuousOn (continuousOn_pi.1 hJc i))
  · exact contDiffOn_pi.2 fun i ↦
      surfaceShift.contDiff.comp_contDiffOn (contDiffOn_pi.1 (hHs τ) i)
  · exact contDiffOn_pi.2 fun i ↦
      surfaceShift.contDiff.comp_contDiffOn (contDiffOn_pi.1 (hJs τ) i)
  · intro τ q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp only [tagCases_left]
      exact isTangentFrame_surfaceShift (fun x hx ↦ (mem_disjUnion _ _).2 (Or.inl hx)) (hHt τ p hp)
    · simp only [tagCases_right]
      exact isTangentFrame_surfaceShift (fun x hx ↦ (mem_disjUnion _ _).2 (Or.inr hx)) (hJt τ p hp)
  · intro τ q hq hK
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> funext i
    · simp only [tagCases_left, frame_disjUnion_left, hHf τ p hp fun h ↦ hK (Or.inl h)]
    · simp only [tagCases_right, frame_disjUnion_right, hJf τ p hp fun h ↦ hK (Or.inr h)]
  · intro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> funext i
    · obtain ⟨U, hU, e⟩ : ∃ U, IsOpen U ∧
          (S.disjUnion T).carrier ∩ U = surfaceTag 0 '' S.carrier := by
        rcases exists_isOpen_disjUnion ((mem_disjUnion _ _).2 (Or.inl ⟨_, hm' hp, rfl⟩) :
          surfaceTag 0 (g p) ∈ (S.disjUnion T).carrier) with ⟨U, hU, -, e⟩ | ⟨U, -, hgU, e⟩
        · exact ⟨U, hU, e⟩
        · obtain ⟨x, -, hx⟩ := e.subset ⟨(mem_disjUnion _ _).2 (Or.inl ⟨_, hm' hp, rfl⟩), hgU⟩
          exact absurd hx (surfaceTag_one_ne_zero _ _)
      simp only [pushFrame, tagCases_left, hH0 p hp, Function.comp_apply,
        frame_disjUnion_left]
      exact (fderivWithin_tagged hU (hm' hp) e
        ((hs _ (hm' hp)).differentiableWithinAt (by simp)) (fun x _ ↦ tagCases_left _ _ x)
        ((S.isTangentFrame _ (hm' hp)).2.2 i)).symm
    · obtain ⟨U, hU, e⟩ : ∃ U, IsOpen U ∧
          (S.disjUnion T).carrier ∩ U = surfaceTag 1 '' T.carrier := by
        rcases exists_isOpen_disjUnion ((mem_disjUnion _ _).2 (Or.inr ⟨_, km' hp, rfl⟩) :
          surfaceTag 1 (g' p) ∈ (S.disjUnion T).carrier) with ⟨U, -, hgU, e⟩ | ⟨U, hU, -, e⟩
        · obtain ⟨x, -, hx⟩ := e.subset ⟨(mem_disjUnion _ _).2 (Or.inr ⟨_, km' hp, rfl⟩), hgU⟩
          exact absurd hx.symm (surfaceTag_one_ne_zero _ _)
        · exact ⟨U, hU, e⟩
      simp only [pushFrame, tagCases_right, hJ0 p hp, Function.comp_apply,
        frame_disjUnion_right]
      exact (fderivWithin_tagged hU (km' hp) e
        ((ks _ (km' hp)).differentiableWithinAt (by simp)) (fun x _ ↦ tagCases_right _ _ x)
        ((T.isTangentFrame _ (km' hp)).2.2 i)).symm
  · intro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> funext i
    · simp only [tagCases_left, frame_disjUnion_left, hH1 p hp]
    · simp only [tagCases_right, frame_disjUnion_right, hJ1 p hp]

/-- Disjoint unions of equivalent framed surfaces are equivalent. -/
theorem IsEquivalent.disjUnion (h : IsEquivalent S S') (h' : IsEquivalent T T') :
    IsEquivalent (S.disjUnion T) (S'.disjUnion T') := by
  obtain ⟨K, hK, f, g, hf⟩ := h
  obtain ⟨K', hK', f', g', hf'⟩ := h'
  exact ⟨K ∪ K', hK.union hK', _, _, hf.disjUnion hf'⟩

end FramedSurface

end CobordismLow
