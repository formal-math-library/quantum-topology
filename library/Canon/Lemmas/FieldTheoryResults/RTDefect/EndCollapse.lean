/-
External collars of bordisms read inside the bordisms.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.BordismPresentation.Model.CollarInset
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Collapsing the rooms at the ends of a bordism

The squeeze of a bordism along the collars of its two ends makes room for an external collar at
each end, and the collapse undoes it and sends the rooms to the ends.  A structure on a bordism
read through the collapse is a product in the rooms.  A homeomorphism that fixes the ends gives
one that carries collar to collar in the rooms and is the first one read through the collapses;
near the ends it is smooth and preserves orientation.

## Main definitions

* `FieldTheoryResults.RTDefect.endSqueeze V`, `FieldTheoryResults.RTDefect.endCollapse V`: squeeze and collapse.

## Main results

* `FieldTheoryResults.RTDefect.exists_homeomorph_rooms`: the homeomorphism carrying room to room.
* `FieldTheoryResults.RTDefect.exists_preservesAt_rooms`: its orientations.
-/

open Set Filter Topology Function Manifold BordismPresentation
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The profile of the collapse: it is zero up to one and the identity from two on. -/
def collapseProfile (t : ℝ) : ℝ :=
  max 0 (min (2 * (t - 1)) t)

/-- The collapse profile is zero up to one. -/
theorem collapseProfile_of_le {t : ℝ} (h : t ≤ 1) : collapseProfile t = 0 :=
  max_eq_left (min_le_of_left_le (by linarith))

/-- The collapse profile is the identity from two on. -/
theorem collapseProfile_of_ge {t : ℝ} (h : 2 ≤ t) : collapseProfile t = t := by
  rw [collapseProfile, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The collapse profile undoes the squeeze. -/
theorem collapseProfile_insetProfile {t : ℝ} (h : 0 ≤ t) :
    collapseProfile (insetProfile 1 t) = t := by
  rcases le_total t 2 with h2 | h2
  · have h1 : insetProfile 1 t = 1 + t / 2 := max_eq_left (by linarith)
    rw [h1, collapseProfile, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [insetProfile_of_le (by linarith), collapseProfile_of_ge h2]

section Collar

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X] [CompactSpace F] [T2Space X]
  {c : EuclideanHalfSpace 1 × F → X}

/-- The collapse along a collar is continuous. -/
theorem continuous_collarTwist_collapseProfile (hc : IsOpenEmbedding c) :
    Continuous (collarTwist c collapseProfile) := by
  have h : Continuous (Function.uncurry fun (_ : Unit) (t : ℝ) => collapseProfile t) := by
    unfold collapseProfile Function.uncurry
    fun_prop
  exact (continuous_collarTwist_family hc h (R := 2) fun _ _ ht =>
    collapseProfile_of_ge ht).comp ((continuous_const (y := ())).prodMk continuous_id)

omit [CompactSpace F] [T2Space X] in
/-- The collapse along a collar sends its room to the end. -/
theorem collarTwist_collapseProfile_room (hc : IsOpenEmbedding c)
    {q : EuclideanHalfSpace 1 × F} (hq : halfLineCoord q.1 ≤ 1) :
    collarTwist c collapseProfile (c q) = c (halfLineMk 0, q.2) := by
  rw [collarTwist_apply hc.injective]
  refine congrArg c (Prod.ext ?_ rfl)
  show halfLineMk (collapseProfile (halfLineCoord q.1)) = _
  rw [collapseProfile_of_le hq]

omit [CompactSpace F] [T2Space X] in
/-- The collapse along a collar undoes the squeeze. -/
theorem collarTwist_collapseProfile_inset (hc : IsOpenEmbedding c) (x : X) :
    collarTwist c collapseProfile (collarTwist c (insetProfile 1) x) = x := by
  rw [collarTwist_collarTwist hc.injective fun t ht => insetProfile_nonneg ht,
    collarTwist_congr hc.injective (φ := collapseProfile ∘ insetProfile 1) (ψ := id)
      fun t ht => collapseProfile_insetProfile ht, collarTwist_id hc.injective]
  rfl

end Collar

open BordismB

variable {m : ℕ} {P Q : ClosedOrientedManifold m} {V V' : BordismB P Q}

/-- The squeeze of a bordism that makes room at both ends. -/
def endSqueeze (V : BordismB P Q) (x : V.carrier) : V.carrier :=
  collarTwist V.outCollar (insetProfile 1) (collarTwist V.inCollar (insetProfile 1) x)

/-- The collapse of a bordism that sends the rooms to the ends and undoes the squeeze. -/
def endCollapse (V : BordismB P Q) (x : V.carrier) : V.carrier :=
  collarTwist V.inCollar collapseProfile (collarTwist V.outCollar collapseProfile x)

/-- The squeeze is continuous. -/
theorem continuous_endSqueeze (V : BordismB P Q) : Continuous (endSqueeze V) :=
  (continuous_collarTwist_insetProfile V.isOpenEmbedding_outCollar 1).comp
    (continuous_collarTwist_insetProfile V.isOpenEmbedding_inCollar 1)

/-- The collapse is continuous. -/
theorem continuous_endCollapse (V : BordismB P Q) : Continuous (endCollapse V) :=
  (continuous_collarTwist_collapseProfile V.isOpenEmbedding_inCollar).comp
    (continuous_collarTwist_collapseProfile V.isOpenEmbedding_outCollar)

/-- A twist of the outgoing collar fixes the incoming one. -/
theorem collarTwist_outCollar_inCollar (V : BordismB P Q) (φ : ℝ → ℝ)
    (q : EuclideanHalfSpace 1 × P.carrier) :
    collarTwist V.outCollar φ (V.inCollar q) = V.inCollar q :=
  collarTwist_of_notMem_range (disjoint_left.1 V.disjoint_range (mem_range_self q)) φ

/-- A twist of the incoming collar fixes the outgoing one. -/
theorem collarTwist_inCollar_outCollar (V : BordismB P Q) (φ : ℝ → ℝ)
    (q : EuclideanHalfSpace 1 × Q.carrier) :
    collarTwist V.inCollar φ (V.outCollar q) = V.outCollar q :=
  collarTwist_of_notMem_range (disjoint_right.1 V.disjoint_range (mem_range_self q)) φ

/-- The collapse undoes the squeeze. -/
theorem endCollapse_endSqueeze (V : BordismB P Q) (x : V.carrier) :
    endCollapse V (endSqueeze V x) = x := by
  rw [endCollapse, endSqueeze, collarTwist_collapseProfile_inset V.isOpenEmbedding_outCollar,
    collarTwist_collapseProfile_inset V.isOpenEmbedding_inCollar]

/-- The collapse sends the room at the incoming end to the end. -/
theorem endCollapse_inCollar (V : BordismB P Q) {q : EuclideanHalfSpace 1 × P.carrier}
    (hq : q.1.1 0 ≤ 1) : endCollapse V (V.inCollar q) = V.inEnd q.2 := by
  rw [endCollapse, collarTwist_outCollar_inCollar,
    collarTwist_collapseProfile_room V.isOpenEmbedding_inCollar hq]
  rfl

/-- The collapse sends the room at the outgoing end to the end. -/
theorem endCollapse_outCollar (V : BordismB P Q) {q : EuclideanHalfSpace 1 × Q.carrier}
    (hq : q.1.1 0 ≤ 1) : endCollapse V (V.outCollar q) = V.outEnd q.2 := by
  rw [endCollapse, collarTwist_collapseProfile_room V.isOpenEmbedding_outCollar hq,
    collarTwist_inCollar_outCollar]
  rfl

/-- Every point lies in one of the rooms or is a squeezed point. -/
theorem mem_rooms_or_mem_range_endSqueeze (V : BordismB P Q) (x : V.carrier) :
    (∃ q, q.1.1 0 ≤ 1 ∧ V.inCollar q = x) ∨ (∃ q, q.1.1 0 ≤ 1 ∧ V.outCollar q = x) ∨
      ∃ x', endSqueeze V x' = x := by
  rcases mem_room_or_mem_range_collarTwist V.isOpenEmbedding_outCollar one_pos x with
    ⟨q, hq, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
  · rcases mem_room_or_mem_range_collarTwist V.isOpenEmbedding_inCollar one_pos y with
      ⟨q, hq, rfl⟩ | ⟨x', rfl⟩
    · exact Or.inl ⟨q, hq, (collarTwist_outCollar_inCollar V _ q).symm⟩
    · exact Or.inr (Or.inr ⟨x', rfl⟩)

/-- **Room to room.**  A homeomorphism of bordisms that fixes the ends gives one that carries
each collar to the collar up to depth one, the squeezes to each other and, read through the
collapses, is the first. -/
theorem exists_homeomorph_rooms (h : V.carrier ≃ₜ V'.carrier)
    (hin : ∀ y, h (V.inEnd y) = V'.inEnd y) (hout : ∀ y, h (V.outEnd y) = V'.outEnd y) :
    ∃ h' : V.carrier ≃ₜ V'.carrier,
      (∀ q : EuclideanHalfSpace 1 × P.carrier, q.1.1 0 ≤ 1 →
        h' (V.inCollar q) = V'.inCollar q) ∧
      (∀ q : EuclideanHalfSpace 1 × Q.carrier, q.1.1 0 ≤ 1 →
        h' (V.outCollar q) = V'.outCollar q) ∧
      (∀ x, h' (endSqueeze V x) = endSqueeze V' (h x)) ∧
      ∀ x, endCollapse V' (h' x) = h (endCollapse V x) := by
  obtain ⟨ψ, hψc, hψ⟩ := exists_homeomorph_collar_eq V.isOpenEmbedding_inCollar
    V'.isOpenEmbedding_inCollar h hin one_pos
  have hψout : ∀ y, ψ (V.outCollar (halfLineMk 0, y)) = V'.outCollar (halfLineMk 0, y) :=
    fun y => by
    have h1 := hψ (V.outCollar (halfLineMk 0, y))
    rwa [collarTwist_inCollar_outCollar,
      show h (V.outCollar (halfLineMk 0, y)) = V'.outCollar (halfLineMk 0, y) from hout y,
      collarTwist_inCollar_outCollar] at h1
  obtain ⟨h', hc, hh'⟩ := exists_homeomorph_collar_eq V.isOpenEmbedding_outCollar
    V'.isOpenEmbedding_outCollar ψ hψout one_pos
  have hcin : ∀ q : EuclideanHalfSpace 1 × P.carrier, q.1.1 0 ≤ 1 →
      h' (V.inCollar q) = V'.inCollar q := fun q hq => by
    have h1 := hh' (V.inCollar q)
    rwa [collarTwist_outCollar_inCollar, hψc q hq, collarTwist_outCollar_inCollar] at h1
  have hsq : ∀ x, h' (endSqueeze V x) = endSqueeze V' (h x) := fun x => by
    rw [endSqueeze, hh', hψ, endSqueeze]
  refine ⟨h', hcin, hc, hsq, fun x => ?_⟩
  rcases mem_rooms_or_mem_range_endSqueeze V x with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨x', rfl⟩
  · rw [hcin q hq, endCollapse_inCollar V' hq, endCollapse_inCollar V hq, hin]
  · rw [hc q hq, endCollapse_outCollar V' hq, endCollapse_outCollar V hq, hout]
  · rw [hsq, endCollapse_endSqueeze, endCollapse_endSqueeze]

/-- A map that carries the incoming collar to the incoming collar up to depth one is smooth with
smooth inverse in the open room and preserves orientation there. -/
theorem isLocalDiffeomorphAt_inRoom (f : V.carrier → V'.carrier)
    (hf : ∀ q : EuclideanHalfSpace 1 × P.carrier, q.1.1 0 ≤ 1 →
      f (V.inCollar q) = V'.inCollar q)
    {q : EuclideanHalfSpace 1 × P.carrier} (hq : q.1.1 0 < 1) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f (V.inCollar q) ∧
      V.orientation.PreservesAt V'.orientation f (V.inCollar q) := by
  have hev : (f ∘ V.inCollar) =ᶠ[𝓝 q] V'.inCollar := by
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord q.1 < 1 from hq)] with p hp
    exact hf p (le_of_lt hp)
  have hd : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f (V.inCollar q) :=
    isLocalDiffeomorphAt_of_eventually_comp_eq (V.isLocalDiffeomorph_inCollar q)
      (V'.isLocalDiffeomorph_inCollar q) hev
  exact ⟨hd, Orientation.PreservesAt.of_comp_right (V.preserves_inCollar q)
    ((V'.preserves_inCollar q).congr_of_eventuallyEq hev.symm)
    (hd.mdifferentiableAt (by simp))
    ((V.isLocalDiffeomorph_inCollar q).mdifferentiableAt (by simp))⟩

/-- A map that carries the outgoing collar to the outgoing collar up to depth one is smooth with
smooth inverse in the open room and preserves orientation there. -/
theorem isLocalDiffeomorphAt_outRoom (f : V.carrier → V'.carrier)
    (hf : ∀ q : EuclideanHalfSpace 1 × Q.carrier, q.1.1 0 ≤ 1 →
      f (V.outCollar q) = V'.outCollar q)
    {q : EuclideanHalfSpace 1 × Q.carrier} (hq : q.1.1 0 < 1) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f (V.outCollar q) ∧
      V.orientation.PreservesAt V'.orientation f (V.outCollar q) := by
  have hev : (f ∘ V.outCollar) =ᶠ[𝓝 q] V'.outCollar := by
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show halfLineCoord q.1 < 1 from hq)] with p hp
    exact hf p (le_of_lt hp)
  have hd : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f (V.outCollar q) :=
    isLocalDiffeomorphAt_of_eventually_comp_eq (V.isLocalDiffeomorph_outCollar q)
      (V'.isLocalDiffeomorph_outCollar q) hev
  exact ⟨hd, Orientation.preservesAt_neg_neg_iff.1 (Orientation.PreservesAt.of_comp_right
    (V.reverses_outCollar q) ((V'.reverses_outCollar q).congr_of_eventuallyEq hev.symm)
    (hd.mdifferentiableAt (by simp))
    ((V.isLocalDiffeomorph_outCollar q).mdifferentiableAt (by simp)))⟩

/-- A component that meets a collar has an interior point in the open room of that collar. -/
theorem exists_half_mem_connectedComponent {F X : Type*} [TopologicalSpace F] [TopologicalSpace X]
    {c : EuclideanHalfSpace 1 × F → X} (hc : Continuous c) {x : X} {q : EuclideanHalfSpace 1 × F}
    (hq : c q ∈ connectedComponent x) :
    c (halfLineMk (1 / 2), q.2) ∈ connectedComponent x := by
  have hpre : IsPreconnected ((fun t => c (t, q.2)) ''
      {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t}) :=
    (isPreconnected_setOf_lt_halfLineCoord (-1)).image _
      (hc.comp (Continuous.prodMk_left q.2)).continuousOn
  have hmem : ∀ t : EuclideanHalfSpace 1, t ∈ {t | -1 < halfLineCoord t} := fun t =>
    lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (halfLineCoord_nonneg t)
  rw [connectedComponent_eq hq]
  exact hpre.subset_connectedComponent ⟨q.1, hmem _, rfl⟩ ⟨_, hmem _, rfl⟩

/-- Away from the collars the squeeze rests. -/
theorem endSqueeze_of_notMem {x : V.carrier} (hi : x ∉ range V.inCollar)
    (ho : x ∉ range V.outCollar) : endSqueeze V x = x := by
  rw [endSqueeze, collarTwist_of_notMem_range hi, collarTwist_of_notMem_range ho]

/-- **Orientations of the homeomorphism carrying room to room.**  It preserves orientation at
an interior point of every component as soon as the first homeomorphism does so. -/
theorem exists_preservesAt_rooms (h h' : V.carrier ≃ₜ V'.carrier)
    (hin : ∀ y, h (V.inEnd y) = V'.inEnd y) (hout : ∀ y, h (V.outEnd y) = V'.outEnd y)
    (hci : ∀ q : EuclideanHalfSpace 1 × P.carrier, q.1.1 0 ≤ 1 →
      h' (V.inCollar q) = V'.inCollar q)
    (hco : ∀ q : EuclideanHalfSpace 1 × Q.carrier, q.1.1 0 ≤ 1 →
      h' (V.outCollar q) = V'.outCollar q)
    (hsq : ∀ x, h' (endSqueeze V x) = endSqueeze V' (h x))
    (ho : ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ (m + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) h y ∧
        V.orientation.PreservesAt V'.orientation h y) (x : V.carrier) :
    ∃ y ∈ connectedComponent x, (𝓡∂ (m + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) h' y ∧
        V.orientation.PreservesAt V'.orientation h' y := by
  have hhalf : ((halfLineMk (1 / 2) : EuclideanHalfSpace 1).1 0) = 1 / 2 :=
    halfLineCoord_mk_of_nonneg (by norm_num)
  by_cases hmi : ∃ q, V.inCollar q ∈ connectedComponent x
  · obtain ⟨q, hq⟩ := hmi
    have hlt : ((halfLineMk (1 / 2), q.2) : EuclideanHalfSpace 1 × P.carrier).1.1 0 < 1 := by
      rw [hhalf]; norm_num
    obtain ⟨hd, hp⟩ := isLocalDiffeomorphAt_inRoom h' hci hlt
    exact ⟨_, exists_half_mem_connectedComponent V.continuous_inCollar hq,
      V.isInteriorPoint_inCollar_halfLineMk (by norm_num) q.2,
      hd.mdifferentiableAt (by simp), hp⟩
  by_cases hmo : ∃ q, V.outCollar q ∈ connectedComponent x
  · obtain ⟨q, hq⟩ := hmo
    have hlt : ((halfLineMk (1 / 2), q.2) : EuclideanHalfSpace 1 × Q.carrier).1.1 0 < 1 := by
      rw [hhalf]; norm_num
    obtain ⟨hd, hp⟩ := isLocalDiffeomorphAt_outRoom h' hco hlt
    refine ⟨_, exists_half_mem_connectedComponent V.continuous_outCollar hq, ?_,
      hd.mdifferentiableAt (by simp), hp⟩
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    rcases V.boundary_eq.subset hb with hb' | ⟨p, hp', hpq⟩
    · exact V.outCollar_notMem_image_inCollar _ _ hb'
    · rw [V.injective_outCollar hpq] at hp'
      have h0 : ((halfLineMk (1 / 2) : EuclideanHalfSpace 1).1 0) = 0 := hp'
      norm_num [hhalf] at h0
  obtain ⟨y, hy, hyi, hyd, hyo⟩ := ho x
  -- the component avoids the collars, before and after
  have hoff : ∀ z ∈ connectedComponent x, endSqueeze V z = z := fun z hz =>
    endSqueeze_of_notMem (fun ⟨q, hq⟩ => hmi ⟨q, hq ▸ hz⟩) fun ⟨q, hq⟩ => hmo ⟨q, hq ▸ hz⟩
  have hend : ∀ {F : Type} [TopologicalSpace F] {c' : EuclideanHalfSpace 1 × F → V'.carrier}
      {c : EuclideanHalfSpace 1 × F → V.carrier}, Continuous c' →
      (∀ y, h (c (halfLineMk 0, y)) = c' (halfLineMk 0, y)) →
      (¬ ∃ q, c q ∈ connectedComponent x) → ∀ z ∈ connectedComponent x, h z ∉ range c' := by
    rintro F _ c' c hc' h0 hno z hz ⟨q, hq⟩
    have hpre : IsPreconnected (range fun t => h.symm (c' (t, q.2))) := by
      have := (isPreconnected_setOf_lt_halfLineCoord (-1)).image _
        (h.symm.continuous.comp (hc'.comp (Continuous.prodMk_left q.2))).continuousOn
      rwa [show {t : EuclideanHalfSpace 1 | -1 < halfLineCoord t} = univ from eq_univ_of_forall
        fun t => lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (halfLineCoord_nonneg t),
        image_univ] at this
    refine hno ⟨(halfLineMk 0, q.2), ?_⟩
    rw [show c (halfLineMk 0, q.2) = h.symm (c' (halfLineMk 0, q.2)) by rw [← h0]; simp,
      connectedComponent_eq hz]
    exact hpre.subset_connectedComponent ⟨q.1, by simp [hq]⟩ ⟨halfLineMk 0, rfl⟩
  have heq : (h : V.carrier → V'.carrier) =ᶠ[𝓝 y] h' := by
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) V.carrier
    filter_upwards [isOpen_connectedComponent.mem_nhds hy] with z hz
    rw [← hoff z hz, hsq, hoff z hz, endSqueeze_of_notMem
      (hend V'.continuous_inCollar hin hmi z hz) (hend V'.continuous_outCollar hout hmo z hz)]
  exact ⟨y, hy, hyi, hyd.congr_of_eventuallyEq heq.symm, hyo.congr_of_eventuallyEq heq⟩

end FieldTheoryResults.RTDefect

end
