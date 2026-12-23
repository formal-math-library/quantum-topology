/-
The pieces of a system in normal position that are neither planar nor outside the mesh are few.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Gaps
import Canon.Bridge.Proofs.KneserMilnor.Count.Partners
import Canon.Bridge.Proofs.KneserMilnor.Count.Spheres

/-!
# The count of the pieces in normal position

A piece in the inside of the mesh which is not planar holds a vertex, or a switch, or a gap which
returns to one sphere, unless it is a strip: a piece with gaps, no switch and no returning gap.
So if strips are planar, the good pieces are no more than the vertices, the sides of the triangles
and the edges together.

* `KneserMilnor.IsStrip`.
* `KneserMilnor.exists_bound_goodPieces_of_strips`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ}

/-- A strip: a piece with a crossing and without vertices, in which no gap returns to one sphere
and the partners of the ends of a gap end a gap. -/
structure IsStrip (K : SimplicialComplex ℝ E) (φ : E → N) (h : N → ℝ) (P : Set N) : Prop where
  apply_vertex_notMem : ∀ v, {v} ∈ K.faces → φ v ∉ P
  exists_crossing : ∃ a, IsCrossing K (h ∘ φ) a ∧ φ a ∈ P
  isGap_of_partners : ∀ a b, IsGap K (h ∘ φ) a b → φ a ∈ P → ∀ s ∈ K.faces, s.card = 3 →
    ∀ a' b', ArePartners (fun _ => h ∘ φ) 1 s a a' → ArePartners (fun _ => h ∘ φ) 1 s b b' →
      IsGap K (h ∘ φ) a' b'
  not_returning : ∀ a b, IsGap K (h ∘ φ) a b → φ a ∈ P →
    φ b ∉ connectedComponentIn {u | h u = 0} (φ a)

/-- If strips are planar, the good pieces of systems in normal position are boundedly many. -/
theorem exists_bound_goodPieces_of_strips [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hK : Canon.IsMesh K φ)
    (hstrip : ∀ h, IsPosition K φ h → ∀ x, 0 ≤ h x → IsStrip K φ h (piece h x) →
      IsPlanar (piece h x)) :
    ∃ B : ℕ, ∀ h, IsPosition K φ h → (goodPieces K φ h).encard ≤ B := by
  classical
  set V := {v | {v} ∈ K.faces}
  set T := {t : Finset E | t ∈ K.faces ∧ t.card = 3}
  set I := {t : Finset E | t ∈ K.faces ∧ t.card = 2}
  have hV : V.Finite := hK.finite.preimage (Finset.singleton_injective.injOn)
  have hT : T.Finite := hK.finite.sep _
  refine ⟨V.ncard + (T ×ˢ (V ×ˢ V)).ncard + I.ncard, fun h hp => ?_⟩
  set A := {P : Set N | (∀ v, {v} ∈ K.faces → φ v ∉ P) ∧ ∃ a b, IsGap K (h ∘ φ) a b ∧
    piece h (φ a) = P ∧ φ b ∈ connectedComponentIn {u | h u = 0} (φ a)}
  let S : Finset E × (E × E) → Set N := fun i =>
    if hc : ∃ c d, IsSwitch K (h ∘ φ) i.1 i.2.1 i.2.2 c d then piece h (φ hc.choose) else ∅
  have hcover : goodPieces K φ h ⊆ (fun v => piece h (φ v)) '' V ∪ S '' (T ×ˢ (V ×ˢ V)) ∪ A := by
    rintro P ⟨⟨x, hx, rfl⟩, hint, -, hplanar⟩
    have hxP : x ∈ piece h x := mem_connectedComponentIn hx
    by_cases hv : ∃ v, {v} ∈ K.faces ∧ φ v ∈ piece h x
    · obtain ⟨v, hvK, hvP⟩ := hv
      exact .inl (.inl ⟨v, hvK, (connectedComponentIn_eq hvP).symm⟩)
    push Not at hv
    by_cases hs : IsStrip K φ h (piece h x)
    · exact absurd (hstrip h hp x hx hs) hplanar
    have hc := hp.exists_crossing_of_not_isPlanar hx (hint hxP) hplanar hv
    by_cases hret : ∀ a b, IsGap K (h ∘ φ) a b → φ a ∈ piece h x →
        φ b ∉ connectedComponentIn {u | h u = 0} (φ a)
    · left
      right
      obtain ⟨a, b, hg, ha, s, hsK, h3, a', b', haa, hbb, hno⟩ :
          ∃ a b, IsGap K (h ∘ φ) a b ∧ φ a ∈ piece h x ∧ ∃ s ∈ K.faces, s.card = 3 ∧ ∃ a' b',
            ArePartners (fun _ => h ∘ φ) 1 s a a' ∧ ArePartners (fun _ => h ∘ φ) 1 s b b' ∧
              ¬ IsGap K (h ∘ φ) a' b' := by
        by_contra! hall
        exact hs ⟨hv, hc, fun a b hg ha s hs h3 a' b' => hall a b hg ha s hs h3 a' b', hret⟩
      obtain ⟨p, hps, q, hqs, c, d, hc', hsw⟩ :=
        (isGap_or_isSwitch hp.isTransverseTo hp.isSmoothNear hp.hasNormalTrace hsK h3 hg haa
          hbb).resolve_left hno
      have hvert : ∀ {u}, u ∈ s → u ∈ V := fun hu =>
        K.down_closed hsK (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty _)
      refine ⟨(s, p, q), ⟨⟨hsK, h3⟩, hvert hps, hvert hqs⟩, ?_⟩
      have hex : ∃ c d, IsSwitch K (h ∘ φ) s p q c d := ⟨c, d, hsw⟩
      obtain ⟨d', hd'⟩ := hex.choose_spec
      simp only [S, dif_pos hex]
      rw [← switch_unique hp.isTransverseTo hp.isSmoothNear hp.hasNormalTrace hsK hsw hd', show piece h x = piece h (φ a) from
        connectedComponentIn_eq ha]
      rcases hc' with rfl | rfl
      · rfl
      · exact hg.piece_eq hp
    · push Not at hret
      obtain ⟨a, b, hg, ha, hb⟩ := hret
      exact .inr ⟨hv, a, b, hg, (connectedComponentIn_eq ha).symm, hb⟩
  have hA : A.encard ≤ I.ncard := hp.encard_returning_le (fun P hP => hP.1) fun P hP => hP.2
  push_cast
  refine (encard_le_encard hcover).trans ((encard_union_le _ _).trans (add_le_add ?_ hA))
  refine (encard_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [hV.cast_ncard_eq]
    exact encard_image_le _ _
  · rw [(hT.prod (hV.prod hV)).cast_ncard_eq]
    exact encard_image_le _ _

end KneserMilnor
