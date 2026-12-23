import Canon.CobordismLow.Framed.Bordism
import Canon.Lemmas.CobordismLow.Submanifold

/-!
# Agreement, translation and gluing of framed surfaces

Framed surfaces that agree on the whole space are equal; translations compose; a set with two
vector fields that near each of its points is a framed surface is one, so framed surfaces that
agree on the overlap of two open sets can be glued.

## Main definitions

* `CobordismLow.FramedSurface.ofLocal`: a framed surface from local agreement with others.
* `CobordismLow.FramedSurface.glue`: two framed surfaces glued along two open sets.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {R S T : FramedSurface} {U U' : Set SurfaceSpace}

/-- Every framed surface agrees with itself. -/
protected theorem AgreeOn.refl (U : Set SurfaceSpace) (S : FramedSurface) : AgreeOn U S S :=
  fun _ _ ↦ ⟨Iff.rfl, rfl⟩

/-- Agreement is symmetric. -/
theorem AgreeOn.symm (h : AgreeOn U S T) : AgreeOn U T S :=
  fun q hq ↦ ⟨(h q hq).1.symm, (h q hq).2.symm⟩

/-- Agreement on a fixed set is transitive. -/
theorem AgreeOn.trans (h : AgreeOn U R S) (h' : AgreeOn U S T) : AgreeOn U R T :=
  fun q hq ↦ ⟨(h q hq).1.trans (h' q hq).1, (h q hq).2.trans (h' q hq).2⟩

/-- Agreement passes to subsets. -/
theorem AgreeOn.mono (h : AgreeOn U S T) (hU : U' ⊆ U) : AgreeOn U' S T :=
  fun q hq ↦ h q (hU hq)

/-- Framed surfaces with the same points and the same frames at them agree. -/
theorem agreeOn_of_eqOn (h : ∀ q ∈ U, q ∈ S.carrier ↔ q ∈ T.carrier)
    (h' : ∀ q ∈ U, q ∈ S.carrier → S.frame q = T.frame q) : AgreeOn U S T := by
  refine fun q hq ↦ ⟨h q hq, ?_⟩
  by_cases hS : q ∈ S.carrier
  · exact h' q hq hS
  · rw [S.frame_eq_zero q hS, T.frame_eq_zero q (mt (h q hq).2 hS)]

/-- Framed surfaces agreeing on the whole space are equal. -/
theorem eq_of_agreeOn_univ (h : AgreeOn univ S T) : S = T :=
  FramedSurface.ext (Set.ext fun q ↦ (h q trivial).1) (funext fun q ↦ (h q trivial).2)

/-- Framed surfaces with the same carrier and the same frames on it are equal. -/
theorem ext_of_eqOn (h : S.carrier = T.carrier) (h' : EqOn S.frame T.frame S.carrier) : S = T :=
  eq_of_agreeOn_univ (agreeOn_of_eqOn (fun q _ ↦ by rw [h]) fun _ _ hq ↦ h' hq)

/-- Framed surfaces agreeing on an open set have the same points near each point of it. -/
theorem AgreeOn.eventually_mem_iff (h : AgreeOn U S T) (hU : IsOpen U) {p : SurfaceSpace}
    (hp : p ∈ U) : ∀ᶠ q in 𝓝 p, q ∈ S.carrier ↔ q ∈ T.carrier :=
  mem_of_superset (hU.mem_nhds hp) fun q hq ↦ (h q hq).1

/-- Framed surfaces agreeing on an open set have the same tangent cones at its points. -/
theorem AgreeOn.tangentConeAt_eq (h : AgreeOn U S T) (hU : IsOpen U) {p : SurfaceSpace}
    (hp : p ∈ U) : tangentConeAt ℝ S.carrier p = tangentConeAt ℝ T.carrier p :=
  tangentConeAt_eq_of_eventually (h.eventually_mem_iff hU hp)

/-- The frame of a surface is continuous on it. -/
theorem continuousOn_frame (S : FramedSurface) : ContinuousOn S.frame S.carrier :=
  S.contDiffOn_frame.continuousOn

/-- The vectors of the frame are tangent. -/
theorem frame_mem_tangentPairs (S : FramedSurface) {p : SurfaceSpace} (hp : p ∈ S.carrier)
    (i : Fin 2) : (p, S.frame p i) ∈ tangentPairs S.carrier :=
  (S.isTangentFrame p hp).mem_tangentPairs i

/-- The points of height less than `a` form an open set. -/
theorem isOpen_belowHeight (a : ℝ) : IsOpen (belowHeight a) :=
  isOpen_lt continuous_fst continuous_const

/-- The points of height greater than `a` form an open set. -/
theorem isOpen_aboveHeight (a : ℝ) : IsOpen (aboveHeight a) :=
  isOpen_lt continuous_const continuous_fst

/-- The points of time less than `a` form an open set. -/
theorem isOpen_beforeTime (a : ℝ) : IsOpen (beforeTime a) :=
  isOpen_lt (continuous_fst.comp continuous_snd) continuous_const

/-- The points of time greater than `a` form an open set. -/
theorem isOpen_afterTime (a : ℝ) : IsOpen (afterTime a) :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_snd)

/-- Membership in a translate. -/
theorem mem_translate {a b : ℝ} {q : SurfaceSpace} :
    q ∈ (S.translate a b).carrier ↔ (q.1 - a, (q.2.1 - b, q.2.2)) ∈ S.carrier := by
  change q - (a, ((b, 0) : ℝ × Ambient)) ∈ S.carrier ↔ _
  rw [show q - (a, ((b, 0) : ℝ × Ambient)) = (q.1 - a, (q.2.1 - b, q.2.2)) by ext <;> simp]

/-- The frame of a translate. -/
theorem frame_translate (a b : ℝ) (q : SurfaceSpace) :
    (S.translate a b).frame q = S.frame (q.1 - a, (q.2.1 - b, q.2.2)) := by
  change S.frame (q - (a, ((b, 0) : ℝ × Ambient))) = _
  rw [show q - (a, ((b, 0) : ℝ × Ambient)) = (q.1 - a, (q.2.1 - b, q.2.2)) by ext <;> simp]

/-- The translate by zero is the surface itself. -/
@[simp]
theorem translate_zero : S.translate 0 0 = S :=
  eq_of_agreeOn_univ fun q _ ↦ by simp [mem_translate, frame_translate]

/-- Translations add. -/
theorem translate_translate (a b a' b' : ℝ) :
    (S.translate a b).translate a' b' = S.translate (a + a') (b + b') :=
  eq_of_agreeOn_univ fun q _ ↦ by simp [mem_translate, frame_translate, sub_sub, add_comm]

/-- Translates of agreeing surfaces agree on the translated set. -/
theorem AgreeOn.translate (h : AgreeOn U S T) (a b : ℝ) :
    AgreeOn {q | (q.1 - a, (q.2.1 - b, q.2.2)) ∈ U} (S.translate a b) (T.translate a b) :=
  fun q hq ↦ by simpa [mem_translate, frame_translate] using h _ hq

/-- A surface invariant in height has the points over each point at height zero. -/
theorem IsHeightInvariant.mem_iff (h : S.IsHeightInvariant) (s : ℝ) (q : SurfaceSpace) :
    q ∈ S.carrier ↔ (s, q.2) ∈ S.carrier := by
  conv_lhs => rw [← h (q.1 - s)]
  simp [mem_translate]

/-- The frame of a surface invariant in height is constant in height. -/
theorem IsHeightInvariant.frame_eq (h : S.IsHeightInvariant) (s : ℝ) (q : SurfaceSpace) :
    S.frame q = S.frame (s, q.2) := by
  conv_lhs => rw [← h (q.1 - s)]
  simp [frame_translate]

/-- A translate in time of a surface invariant in height is invariant in height. -/
theorem IsHeightInvariant.translate (h : S.IsHeightInvariant) (b : ℝ) :
    (S.translate 0 b).IsHeightInvariant := fun a ↦ by
  rw [translate_translate, zero_add, add_zero]
  conv_rhs => rw [← h a, translate_translate, add_zero, zero_add]

/-- A set with two vector fields, zero off it, that near each of its points agree with a framed
surface, as a framed surface. -/
def ofLocal (C : Set SurfaceSpace) (F : SurfaceSpace → Fin 2 → SurfaceSpace)
    (hF : ∀ p ∉ C, F p = 0)
    (h : ∀ p ∈ C, ∃ T : FramedSurface, ∀ᶠ q in 𝓝 p, (q ∈ C ↔ q ∈ T.carrier) ∧ F q = T.frame q) :
    FramedSurface where
  carrier := C
  frame := F
  isSubmanifold := IsSubmanifold.of_local fun p hp ↦
    let ⟨T, hT⟩ := h p hp
    ⟨T.carrier, T.isSubmanifold, hT.mono fun _ hq ↦ hq.1⟩
  contDiffOn_frame p hp := by
    obtain ⟨T, hT⟩ := h p hp
    have hset : C =ᶠ[𝓝 p] T.carrier := eventuallyEq_set.2 (hT.mono fun _ hq ↦ hq.1)
    exact ((T.contDiffOn_frame p (hT.self_of_nhds.1.1 hp)).congr_set hset.symm
      ).congr_of_eventuallyEq_of_mem (nhdsWithin_le_nhds (hT.mono fun _ hq ↦ hq.2)) hp
  isTangentFrame p hp := by
    obtain ⟨T, hT⟩ := h p hp
    rw [isTangentFrame_congr (hT.mono fun _ hq ↦ hq.1), hT.self_of_nhds.2]
    exact T.isTangentFrame p (hT.self_of_nhds.1.1 hp)
  frame_eq_zero := hF

open scoped Classical in
/-- Two framed surfaces that agree where the open sets `U` and `U'` meet, each cut down to its
open set and put together. -/
def glue (S T : FramedSurface) (hU : IsOpen U) (hU' : IsOpen U') (h : AgreeOn (U ∩ U') S T) :
    FramedSurface :=
  ofLocal (S.carrier ∩ U ∪ T.carrier ∩ U')
    (fun q ↦ if q ∈ U then S.frame q else if q ∈ U' then T.frame q else 0)
    (fun q hq ↦ by
      simp only [mem_union, mem_inter_iff, not_or, not_and] at hq
      split_ifs with h₁ h₂
      · exact S.frame_eq_zero q fun hS ↦ hq.1 hS h₁
      · exact T.frame_eq_zero q fun hT ↦ hq.2 hT h₂
      · rfl)
    (by
      rintro p (⟨-, hp⟩ | ⟨-, hp⟩)
      · exact ⟨S, mem_of_superset (hU.mem_nhds hp) fun q hq ↦
          ⟨⟨fun hq' ↦ hq'.elim And.left fun hT ↦ (h q ⟨hq, hT.2⟩).1.2 hT.1,
            fun hS ↦ Or.inl ⟨hS, hq⟩⟩, if_pos hq⟩⟩
      · refine ⟨T, mem_of_superset (hU'.mem_nhds hp) fun q hq ↦ ⟨⟨fun hq' ↦ hq'.elim
          (fun hS ↦ (h q ⟨hS.2, hq⟩).1.1 hS.1) And.left, fun hT ↦ Or.inr ⟨hT, hq⟩⟩, ?_⟩⟩
        by_cases hqU : q ∈ U
        · rw [if_pos hqU]
          exact (h q ⟨hqU, hq⟩).2
        · rw [if_neg hqU, if_pos hq])

/-- The glued surface is the first one on its open set. -/
theorem agreeOn_glue_left (hU : IsOpen U) (hU' : IsOpen U') (h : AgreeOn (U ∩ U') S T) :
    AgreeOn U (glue S T hU hU' h) S := fun q hq ↦
  ⟨⟨fun hq' ↦ hq'.elim And.left fun hT ↦ (h q ⟨hq, hT.2⟩).1.2 hT.1, fun hS ↦ Or.inl ⟨hS, hq⟩⟩,
    if_pos hq⟩

/-- The glued surface is the second one on its open set. -/
theorem agreeOn_glue_right (hU : IsOpen U) (hU' : IsOpen U') (h : AgreeOn (U ∩ U') S T) :
    AgreeOn U' (glue S T hU hU' h) T := by
  refine fun q hq ↦ ⟨⟨fun hq' ↦ hq'.elim (fun hS ↦ (h q ⟨hS.2, hq⟩).1.1 hS.1) And.left,
    fun hT ↦ Or.inr ⟨hT, hq⟩⟩, ?_⟩
  classical
  change (if q ∈ U then S.frame q else if q ∈ U' then T.frame q else 0) = _
  by_cases hqU : q ∈ U
  · rw [if_pos hqU]
    exact (h q ⟨hqU, hq⟩).2
  · rw [if_neg hqU, if_pos hq]

/-- The part of a framed surface in an open set is a framed surface. -/
def restrict (S : FramedSurface) (hU : IsOpen U) : FramedSurface :=
  glue S S hU isOpen_empty (AgreeOn.refl _ _)

/-- The part in an open set has the points of the surface in that set. -/
theorem mem_restrict (hU : IsOpen U) {q : SurfaceSpace} :
    q ∈ (S.restrict hU).carrier ↔ q ∈ S.carrier ∧ q ∈ U :=
  ⟨fun h ↦ h.elim id fun h ↦ h.2.elim, fun h ↦ Or.inl h⟩

/-- The part in an open set agrees there with the surface. -/
theorem agreeOn_restrict (hU : IsOpen U) : AgreeOn U (S.restrict hU) S :=
  agreeOn_glue_left hU isOpen_empty _

end FramedSurface

/-- The sheet of a framed 0-manifold does not change under translations of the plane. -/
theorem FramedPoints.translate_sheet (X : FramedPoints) (a b : ℝ) :
    X.sheet.translate a b = X.sheet :=
  FramedSurface.eq_of_agreeOn_univ fun q _ ↦ by
    rw [FramedSurface.mem_translate, FramedSurface.frame_translate]
    exact ⟨Iff.rfl, rfl⟩

/-- The sheet of a framed 0-manifold is invariant in height. -/
theorem FramedPoints.isHeightInvariant_sheet (X : FramedPoints) : X.sheet.IsHeightInvariant :=
  fun a ↦ X.translate_sheet a 0

/-- A set that is compact over each compact part of the plane of heights and times is closed. -/
theorem isClosed_of_isCompact_inter {C : Set SurfaceSpace}
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (C ∩ heightTime ⁻¹' K)) : IsClosed C := by
  refine isClosed_iff_frequently.2 fun p hp ↦ ?_
  obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds (heightTime p)
  have hev : ∀ᶠ q in 𝓝 p, q ∈ heightTime ⁻¹' K :=
    continuous_heightTime.continuousAt.eventually hKp
  exact ((h K hK).isClosed.mem_of_frequently_of_tendsto (hp.and_eventually hev) tendsto_id).1

end CobordismLow
