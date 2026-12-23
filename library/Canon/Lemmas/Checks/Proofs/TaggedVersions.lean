/-
Compatibility of two arcs and of the tagged arcs that represent them.
-/
import Canon.Lemmas.Checks.Proofs.ArcComplex
import Canon.Lemmas.Checks.Proofs.PuncturedMonogon
import Canon.Lemmas.FurtherTheory.MarkedSurface.TaggedNaming
import Canon.MarkedSurface.SnakeGraph.ClusterArc
import Canon.MarkedSurface.TaggedArc.Witnesses.DigonTagged

/-!
# Compatibility of arcs and of their tagged versions

On a bordered surface with marked points, two arcs are compatible exactly when their tagged
versions are, unless they are different loops that enclose the same puncture. Two such loops are
not compatible, though their tagged versions can be: this happens in the once-punctured digon.

## Main results

* `isTaggedVersion_iff`, `existsUnique_isTaggedVersion`, `compatible_iff_taggedVersion`,
  `exists_loops_digon`.
-/

open Set Filter
open scoped Manifold ContDiff

namespace Checks.TaggedVersions

open MarkedSurface

section ArcSystem

variable {A V : Type*} {S : ArcSystem A V}

/-- A loop and an arc that is no enclosing loop are compatible when their tagged arcs are. -/
theorem compatible_of_tag {l a c : A} {b : V} (hl : S.IsLoop l a b) (hc : ¬ S.IsEnclosing c)
    (h : (S.tag l).Compatible (S.tag c)) : S.Compatible c l := by
  obtain ⟨e1, e2⟩ := ArcSystem.tag_of_isLoop hl
  obtain ⟨f1, f2⟩ := ArcSystem.tag_of_not_isEnclosing hc
  simp only [ArcSystem.Tagged.Compatible, e1, e2, f1, f2] at h
  by_cases hca : c = a
  · exact hca ▸ S.compatible_symm (S.compatible_of_isLoop hl)
  · refine (S.compatible_loop_iff hl hca).2 ⟨S.compatible_symm h.1, fun hb => ?_⟩
    simpa using h.2.1 (Ne.symm hca) b (ArcSystem.mem_ends_of_isLoop hl) hb

/-- Two arcs of an arc system are compatible exactly when their tagged arcs are and they are not
different loops around one puncture. -/
theorem compatible_iff_tag {c d : A} : S.Compatible c d ↔ (S.tag c).Compatible (S.tag d) ∧
    ∀ a a' b, S.IsLoop c a b → S.IsLoop d a' b → c = d := by
  refine ⟨fun h => ⟨ArcSystem.compatible_tag h, fun a a' b hc hd => ?_⟩, fun ⟨h, hne⟩ => ?_⟩
  · by_cases ha : a = a'
    · exact S.isLoop_unique hc (ha ▸ hd)
    · have h1 := (S.compatible_loop_iff hd fun e =>
        ArcSystem.not_isEnclosing_of_isLoop hd ⟨a, b, e ▸ hc⟩).1 h
      exact absurd (ArcSystem.mem_ends_of_isLoop hd)
        ((S.compatible_loop_iff hc (Ne.symm ha)).1 (S.compatible_symm h1.1)).2
  by_cases hc : S.IsEnclosing c <;> by_cases hd : S.IsEnclosing d
  · obtain ⟨a, b, hc⟩ := hc
    obtain ⟨a', b', hd⟩ := hd
    obtain ⟨e1, e2⟩ := ArcSystem.tag_of_isLoop hc
    obtain ⟨f1, f2⟩ := ArcSystem.tag_of_isLoop hd
    simp only [ArcSystem.Tagged.Compatible, e1, e2, f1, f2, mem_singleton_iff] at h
    have hb1 := ArcSystem.mem_ends_of_isLoop hc
    have hb2 := ArcSystem.mem_ends_of_isLoop hd
    by_cases hb : b = b'
    · exact hne a a' b hc (hb ▸ hd) ▸ S.compatible_refl c
    by_cases ha : a = a'
    · subst ha
      obtain ⟨-, q, -, hq, -⟩ := S.ends_of_isLoop hc
      obtain ⟨p, hp, h⟩ := h.2.2 rfl
      grind
    · refine S.compatible_symm ((S.compatible_loop_iff hc fun e =>
        ArcSystem.not_isEnclosing_of_isLoop hc ⟨a', b', e ▸ hd⟩).2 ⟨S.compatible_symm
          ((S.compatible_loop_iff hd ha).2 ⟨h.1, fun e => ?_⟩), fun e => ?_⟩)
      · exact hb ((h.2.1 ha b' e hb2).2 rfl).symm
      · exact hb ((h.2.1 ha b hb1 (ArcSystem.ends_subset_of_isLoop hd e)).1 rfl)
  · obtain ⟨a, b, hc⟩ := hc
    exact S.compatible_symm (compatible_of_tag hc hd h)
  · obtain ⟨a, b, hd⟩ := hd
    exact compatible_of_tag hd hc (ArcSystem.Tagged.compatible_symm h)
  · have := h.1
    rwa [(ArcSystem.tag_of_not_isEnclosing hc).1, (ArcSystem.tag_of_not_isEnclosing hd).1] at this

end ArcSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {M : Finset S} {κ : Type*}
  {T : κ → Arc (𝓡∂ 2) M} {i j : κ} {α β : TaggedArc (𝓡∂ 2) M}

/-- Arcs read as orbits of pairs of cusps are compatible exactly when their tagged versions are and
they are not different loops that enclose one puncture. -/
theorem compatible_iff_of_hasEnoughEdges {G C E ι : Type*} [Group G] [CircularOrder C]
    [MulAction G C] [FareySet.IsFareyAction G C] [TopologicalSpace E] [MulAction G E]
    [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
    (L : FareySet.IdealTriangulation G p cusp ι) (hι : L.HasEnoughEdges)
    (hα : IsTaggedVersion T i α) (hβ : IsTaggedVersion T j β) :
    (T i).Compatible (T j) ↔ α.Compatible β ∧
      ∀ a a' b, (T i).IsEnclosingLoop a b → (T j).IsEnclosingLoop a' b → T i = T j := by
  rw [← compatible_arcOrbit_iff L, ← compatible_taggedOrbit_iff L hι,
    (FurtherTheory.MarkedSurface.taggedOrbit_eq_tag_iff L hι _ _).2 hα,
    (FurtherTheory.MarkedSurface.taggedOrbit_eq_tag_iff L hι _ _).2 hβ]
  refine (compatible_iff_tag (S := L.arcSystem hι)).trans (and_congr_right fun _ => ?_)
  refine ⟨fun h a a' b ha ha' => ?_, fun h o o' q ho ho' => ?_⟩
  · obtain ⟨q, hq, hl⟩ := (isEnclosingLoop_iff L).1 ha
    obtain ⟨q', hq', hl'⟩ := (isEnclosingLoop_iff L).1 ha'
    obtain rfl := markedPoint_injective L (hq.trans hq'.symm)
    exact arcOrbit_injective L (h _ _ q hl hl')
  · obtain ⟨a, rfl⟩ := arcOrbit_surjective L o
    obtain ⟨a', rfl⟩ := arcOrbit_surjective L o'
    exact congrArg _ (h a a' (markedPoint L q) ((isEnclosingLoop_iff L).2 ⟨q, rfl, ho⟩)
      ((isEnclosingLoop_iff L).2 ⟨q, rfl, ho'⟩))

/-- **Compatibility of two arcs of a bordered surface and of the tagged arcs that represent them**
(Remark 7.6 of Fomin, Shapiro and Thurston): the two agree, unless the arcs are different loops
that enclose the same puncture. Such loops are never compatible. -/
theorem compatible_iff_taggedVersion [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsBordered o M) (hα : IsTaggedVersion T i α) (hβ : IsTaggedVersion T j β) :
    (T i).Compatible (T j) ↔ α.Compatible β ∧
      ∀ a a' b, (T i).IsEnclosingLoop a b → (T j).IsEnclosingLoop a' b → T i = T j := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  exact compatible_iff_of_hasEnoughEdges L (hS.hasEnoughEdges L) hα hβ

/-- **Every arc of a bordered surface has exactly one tagged version** (Definition 7.2 of Fomin,
Shapiro and Thurston): a loop that cuts out a once-punctured monogon encloses exactly one arc. -/
theorem existsUnique_isTaggedVersion [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsBordered o M) (T : κ → Arc (𝓡∂ 2) M) (i : κ) : ∃! α, IsTaggedVersion T i α := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hb := taggedOrbit_bijective L hι
  have h := FurtherTheory.MarkedSurface.taggedOrbit_eq_tag_iff L hι
  obtain ⟨α, hα⟩ := hb.2 ((L.arcSystem hι).tag (arcOrbit L (T i)))
  exact ⟨α, (h _ _).1 hα, fun β hβ => hb.1 (((h _ _).2 hβ).trans hα.symm)⟩

/-- **The tagged version of an arc of a bordered surface** (Definition 7.2 of Fomin, Shapiro and
Thurston): the arc itself with both ends plain, if it cuts out no once-punctured monogon; otherwise
it is a loop, based at `a` with the puncture `b` inside, and its tagged version is the only arc
between `a` and `b` that is compatible with the loop, plain at `a` and notched at `b`. -/
theorem isTaggedVersion_iff [ConnectedSpace S]
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {o : Manifold.Orientation (𝓡∂ 2) S}
    (hS : IsBordered o M) : IsTaggedVersion T i α ↔
      (¬ (T i).CutsOutOncePuncturedMonogon ∧ α.arc = T i ∧ α.notched = ∅) ∨
      ∃ a b, (T i).ends = {a} ∧
        (∃ C, (T i).IsRepresentative C ∧ ∃ e : Metric.closedBall (0 : ℂ) 1 → S,
          Topology.IsEmbedding e ∧ e '' {z | (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1} = C ∧
            (range e ∩ ↑M) \ C = {b}) ∧
        (∀ β : Arc (𝓡∂ 2) M, β.ends = {a, b} ∧ β.Compatible (T i) ↔ β = α.arc) ∧
        α.notched = {b} := by
  have hloop {β β' : Arc (𝓡∂ 2) M} {b : S} (h : (T i).IsEnclosingLoop β b)
      (h' : (T i).IsEnclosingLoop β' b) : β = β' := by
    obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, -⟩ := hS.exists_isPositiveLift
    have := L.isFareyAction
    obtain ⟨q, -, hl⟩ := (isEnclosingLoop_iff L).1 h
    obtain ⟨q', -, hl'⟩ := (isEnclosingLoop_iff L).1 h'
    exact arcOrbit_injective L ((L.arcSystem (hS.hasEnoughEdges L)).eq_of_isLoop hl hl').1
  refine or_comm.trans (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨r, p, h, rfl, hp⟩
    obtain ⟨-, C, C', hC, -, e, he, hcirc, -, hb⟩ := id h
    have hcard : ((range e ∩ ↑M) \ C).ncard = 1 := by rw [hb, ncard_singleton]
    obtain ⟨a, b, ha, -, -, huniq, β, hβ, hiff⟩ :=
      PuncturedMonogon.exists_base_and_puncture hS ⟨C, hC, e, he, hcirc, hcard⟩
    obtain rfl := singleton_injective (hb.symm.trans (huniq C e hC he hcirc hcard))
    exact ⟨a, p, ha, ⟨C, hC, e, he, hcirc, hb⟩, fun β' => hloop hβ h ▸ hiff β', hp⟩
  · rintro ⟨a, b, ha, ⟨C, hC, e, he, hcirc, hb⟩, hα, hn⟩
    have hcard : ((range e ∩ ↑M) \ C).ncard = 1 := by rw [hb, ncard_singleton]
    obtain ⟨a', b', ha', -, -, huniq, β, hβ, hiff⟩ :=
      PuncturedMonogon.exists_base_and_puncture hS ⟨C, hC, e, he, hcirc, hcard⟩
    obtain rfl := singleton_injective (hb.symm.trans (huniq C e hC he hcirc hcard))
    obtain rfl := singleton_injective (ha.symm.trans ha')
    exact ⟨β, b, hβ, ((hα β).1 ((hiff β).2 rfl)).symm, hn⟩

open DigonModel in
/-- **Compatible tagged arcs can represent loops that are not compatible**: this happens in the
digon with one puncture. -/
theorem exists_loops_digon :
    ∃ (c : Fin 2 → Arc (𝓡∂ 2) marked) (α β : TaggedArc (𝓡∂ 2) marked),
      IsTaggedVersion c 0 α ∧ IsTaggedVersion c 1 β ∧ α.Compatible β ∧
        ¬ (c 0).Compatible (c 1) := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, -⟩ := realisation.exists_isPositiveLift
  have := L.isFareyAction
  have hι : L.HasEnoughEdges := fun _ _ _ _ => by simp [Nat.card_eq_fintype_card, realisation]
  obtain ⟨p₁, α, p₂, β, V, h1, h2, hne, hp₁, hp₂, hα, hβ, -, V0, -, V2, V3, -⟩ :=
    exists_taggedFlipGraph_cycle
  -- an arc with a plain and a notched version in one triangulation has a loop around it
  have key {γ δ : TaggedArc (𝓡∂ 2) marked} {i : Fin 4} (hV : (V i).1 = {γ, δ})
      (h : γ.arc = δ.arc) (hγ : γ.notched = ∅) (hδ : δ.notched = {centre}) :
      ∃ c : Arc (𝓡∂ 2) marked, c.IsEnclosingLoop δ.arc centre := by
    have hγδ : γ ≠ δ := fun e => by simp [e, hδ] at hγ
    obtain ⟨x, hx, hxc⟩ := ((V i).2.1 (hV ▸ mem_insert γ _) (hV ▸ Or.inr rfl) hγδ).2.2 h
    obtain ⟨hc, hpun⟩ := δ.notched_subset (hδ ▸ rfl : centre ∈ δ.notched)
    obtain ⟨q, hq⟩ := exists_markedPoint_eq L hpun.1
    rw [h, ends_eq_image_markedPoint L] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨l, hl⟩ := (L.arcSystem hι).exists_isLoop
      ((isPuncture_markedPoint_iff L q).1 (hq ▸ hpun))
      ((markedPoint_mem_ends_iff L δ.arc q).1 (hq ▸ hc)) hr fun e => by
        simp [hγ, hδ, ← hq, e] at hxc
    obtain ⟨c, rfl⟩ := arcOrbit_surjective L l
    exact ⟨c, (isEnclosingLoop_iff L).2 ⟨q, hq, hl⟩⟩
  obtain ⟨c, hc⟩ := key V0 h1 hp₁ hα
  obtain ⟨d, hd⟩ := key V2 h2 hp₂ hβ
  have hαc : IsTaggedVersion ![c, d] 0 α := Or.inl ⟨α.arc, centre, hc, rfl, hα⟩
  have hβd : IsTaggedVersion ![c, d] 1 β := Or.inl ⟨β.arc, centre, hd, rfl, hβ⟩
  have harc : α.arc ≠ β.arc := fun e => hne (h2.trans (e.symm.trans h1.symm))
  refine ⟨![c, d], α, β, hαc, hβd, (V 3).2.1 (V3 ▸ mem_insert α _) (V3 ▸ Or.inr rfl)
    fun e => harc (e ▸ rfl), fun h => harc ?_⟩
  obtain rfl : c = d := ((compatible_iff_of_hasEnoughEdges L hι hαc hβd).1 h).2 _ _ _ hc hd
  obtain ⟨q, -, hq⟩ := (isEnclosingLoop_iff L).1 hc
  obtain ⟨r, -, hr⟩ := (isEnclosingLoop_iff L).1 hd
  exact arcOrbit_injective L ((L.arcSystem hι).eq_of_isLoop hq hr).1

end Checks.TaggedVersions
