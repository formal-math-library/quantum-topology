import Canon.Lemmas.CombinatorialMap.Move
import Canon.Lemmas.CombinatorialMap.SurfaceMoves

/-!
# Moves inside a connected set of faces

A face cut of a map on the sphere is a set `R` of faces such that `R` and its complement are
non-empty and each is connected through edges with both sides in it, with `n ≥ 2` edges between
them. The moves M1 and M2 inside `R` or inside its complement keep this.

## Main results

* `CombinatorialMapB.IsFaceCut`: the notion.
* `CombinatorialMapB.IsEdgeErasure.isFaceCut_iff`: erasing an edge keeps it.
* `CombinatorialMapB.IsVertexErasure.isFaceCut_iff`: erasing a vertex keeps it.
-/

universe u

namespace CombinatorialMapB

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']

/-- Two faces of a set are next to each other when an edge has them as its sides. -/
def FaceStep (M : CombinatorialMapB D V E F) (R : Set F) (f g : F) : Prop :=
  ∃ z, M.face z = f ∧ M.face (M.flip z) = g ∧ f ∈ R ∧ g ∈ R

/-- The darts of the edges between a set of faces and the other faces that have their face in the
set; there is one for each such edge. -/
def cutDarts (M : CombinatorialMapB D V E F) (R : Set F) : Set D :=
  {z | M.face z ∈ R ∧ M.face (M.flip z) ∉ R}

/-- A set of faces of a map on the sphere that is connected through its inner edges, with a
connected complement, and with `n ≥ 2` edges between it and its complement. -/
structure IsFaceCut (M : CombinatorialMapB D V E F) (R : Set F) (n : ℕ) : Prop where
  hasGenus : M.HasGenus 0
  nonempty : R.Nonempty
  compl_nonempty : Rᶜ.Nonempty
  connected : ∀ f ∈ R, ∀ g ∈ R, Relation.ReflTransGen (M.FaceStep R) f g
  connected_compl : ∀ f ∈ Rᶜ, ∀ g ∈ Rᶜ, Relation.ReflTransGen (M.FaceStep Rᶜ) f g
  ncard_cutDarts : (M.cutDarts R).ncard = n
  two_le : 2 ≤ n

/-- Two maps matched on components are connected together. -/
theorem connected_iff_of_component (M : CombinatorialMapB D V E F)
    (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (σ : M'.Component ≃ M.Component)
    (hσ : ∀ x, σ (M'.component x) = M.component (ι x)) :
    (Nonempty D ∧ ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') ↔
      (Nonempty D' ∧ ∀ d d' : D', ∃ s ∈ Subgroup.closure {M'.rot, M'.flip}, s d = d') := by
  constructor
  · rintro ⟨⟨d₀⟩, h⟩
    obtain ⟨x, -⟩ := Quotient.exists_rep (σ.symm (M.component d₀))
    refine ⟨⟨x⟩, fun a b => ?_⟩
    have h1 : M'.component b = M'.component a := σ.injective (by
      rw [hσ, hσ]
      obtain ⟨s, hs, hd⟩ := h (ι a) (ι b)
      exact Quotient.sound' ⟨⟨s, hs⟩, hd⟩)
    obtain ⟨⟨s, hs⟩, hd⟩ := Quotient.exact' h1
    exact ⟨s, hs, hd⟩
  · rintro ⟨⟨x⟩, h⟩
    refine ⟨⟨ι x⟩, fun a b => ?_⟩
    have hall : ∀ c, M.component c = M.component (ι x) := fun c => by
      obtain ⟨y, hy⟩ := Quotient.exists_rep (σ.symm (M.component c))
      obtain ⟨s, hs, hd⟩ := h x y
      rw [← hσ x, ← show M'.component y = M'.component x from Quotient.sound' ⟨⟨s, hs⟩, hd⟩]
      exact ((congrArg σ hy).trans (σ.apply_symm_apply _)).symm
    obtain ⟨⟨s, hs⟩, hd⟩ := Quotient.exact' ((hall b).trans (hall a).symm)
    exact ⟨s, hs, hd⟩

/-- Connectedness of a set of faces passes between two maps whose faces correspond along a map
`π` that is compatible with the sides of edges and whose fibres are connected. -/
theorem forall_reflTransGen_iff (M : CombinatorialMapB D V E F)
    (M' : CombinatorialMapB D' V' E' F') (π : F → F') (hπ : Function.Surjective π)
    (R : Set F) (R' : Set F') (hR : ∀ f, π f ∈ R' ↔ f ∈ R)
    (hdown : ∀ z, π (M.face z) = π (M.face (M.flip z)) ∨
      ∃ x, π (M.face z) = M'.face x ∧ π (M.face (M.flip z)) = M'.face (M'.flip x))
    (hup : ∀ x, ∃ z, π (M.face z) = M'.face x ∧ π (M.face (M.flip z)) = M'.face (M'.flip x))
    (hfib : ∀ f g, π f = π g → f ∈ R → Relation.ReflTransGen (M.FaceStep R) f g) :
    (∀ f ∈ R, ∀ g ∈ R, Relation.ReflTransGen (M.FaceStep R) f g) ↔
      ∀ f ∈ R', ∀ g ∈ R', Relation.ReflTransGen (M'.FaceStep R') f g := by
  constructor
  · intro h f' hf g' hg
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    have hp := h f ((hR f).1 hf) g ((hR g).1 hg)
    clear hg
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨z, rfl, rfl, ha, hb⟩ := hstep
      rcases hdown z with e | ⟨x, e1, e2⟩
      · rwa [← e]
      · exact ih.tail ⟨x, e1.symm, e2.symm, (hR _).2 ha, (hR _).2 hb⟩
  · intro h f hf g hg
    have key : ∀ a', Relation.ReflTransGen (M'.FaceStep R') (π f) a' →
        ∀ g, π g = a' → Relation.ReflTransGen (M.FaceStep R) f g := by
      intro a' hp
      induction hp with
      | refl => exact fun g hg => hfib f g hg.symm hf
      | tail hp hstep ih =>
        obtain ⟨x, rfl, rfl, ha, hb⟩ := hstep
        intro g hg
        obtain ⟨z, e1, e2⟩ := hup x
        rw [← e1, hR] at ha
        rw [← e2, hR] at hb
        exact ((ih _ e1).tail ⟨z, rfl, rfl, ha, hb⟩).trans (hfib _ g (e2.trans hg.symm) hb)
    exact key _ (h _ ((hR f).2 hf) _ ((hR g).2 hg)) g rfl

/-- A non-empty set of faces has a non-empty image. -/
theorem nonempty_iff_of_surjective {π : F → F'} (hπ : Function.Surjective π) {R : Set F}
    {R' : Set F'} (hR : ∀ f, π f ∈ R' ↔ f ∈ R) : R.Nonempty ↔ R'.Nonempty := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨π f, (hR f).2 hf⟩
  · rintro ⟨f', hf⟩
    obtain ⟨f, rfl⟩ := hπ f'
    exact ⟨f, (hR f).1 hf⟩

variable {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {R : Set F} {R' : Set F'} {n : ℕ}

namespace IsEdgeErasure

/-- A set after erasing an edge with both sides in the set or both outside it, read on the faces
before. -/
theorem faceMap_mem_iff (h : M.IsEdgeErasure M' ι d)
    (hd : M.face d ∈ R ↔ M.face (M.flip d) ∈ R)
    (hR : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) (f : F) : h.faceMap f ∈ R' ↔ f ∈ R := by
  obtain ⟨x, hx, rfl | ⟨h1, h2⟩⟩ := h.exists_faceMap_eq f
  · rw [hx, hR]
  · rw [hx, hR]
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> rw [← h2]
    · exact hd.symm
    · exact hd

/-- Erasing an edge inside a set of faces or inside its complement keeps face cuts. -/
theorem isFaceCut_iff (h : M.IsEdgeErasure M' ι d)
    (hd : M.face d ∈ R ↔ M.face (M.flip d) ∈ R)
    (hR : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) : M.IsFaceCut R n ↔ M'.IsFaceCut R' n := by
  have hπ : ∀ f, h.faceMap f ∈ R' ↔ f ∈ R := h.faceMap_mem_iff hd hR
  have hπc : ∀ f, h.faceMap f ∈ R'ᶜ ↔ f ∈ Rᶜ := fun f => not_congr (hπ f)
  have hdc : M.face d ∈ Rᶜ ↔ M.face (M.flip d) ∈ Rᶜ := not_congr hd
  have hdown : ∀ z, h.faceMap (M.face z) = h.faceMap (M.face (M.flip z)) ∨
      ∃ x, h.faceMap (M.face z) = M'.face x ∧
        h.faceMap (M.face (M.flip z)) = M'.face (M'.flip x) := by
    intro z
    by_cases h1 : z = d ∨ z = M.flip d
    · refine Or.inl ((h.faceMap_eq_iff _ _).2 (Or.inr ?_))
      rcases h1 with rfl | rfl
      · exact ⟨Or.inl rfl, Or.inr rfl⟩
      · exact ⟨Or.inr rfl, Or.inl (by rw [M.flip_flip])⟩
    · obtain ⟨x, rfl⟩ := h.exists_eq (fun e => h1 (Or.inl e)) (fun e => h1 (Or.inr e))
      exact Or.inr ⟨x, h.faceMap_face x, by rw [← h.flip_apply, h.faceMap_face]⟩
  have hup : ∀ x, ∃ z, h.faceMap (M.face z) = M'.face x ∧
      h.faceMap (M.face (M.flip z)) = M'.face (M'.flip x) := fun x =>
    ⟨ι x, h.faceMap_face x, by rw [← h.flip_apply, h.faceMap_face]⟩
  have hfib : ∀ S : Set F, (M.face d ∈ S ↔ M.face (M.flip d) ∈ S) → ∀ f g,
      h.faceMap f = h.faceMap g → f ∈ S → Relation.ReflTransGen (M.FaceStep S) f g := by
    intro S hS f g e hf
    rcases (h.faceMap_eq_iff f g).1 e with rfl | ⟨h1, h2⟩
    · exact .refl
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact .refl
    · exact .single ⟨d, rfl, rfl, hf, hS.1 hf⟩
    · exact .single ⟨M.flip d, rfl, by rw [M.flip_flip], hf, hS.2 hf⟩
    · exact .refl
  have hgen : M.HasGenus 0 ↔ M'.HasGenus 0 := by
    obtain ⟨σ, hσ⟩ := h.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    simp only [HasGenus, ← and_assoc, h1, h.card_sub_card_add_card]
  have hcut : M.cutDarts R = ι '' M'.cutDarts R' := by
    ext z
    simp only [cutDarts, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, rfl⟩ := h.exists_eq (y := z) (fun e => h2 (e ▸ hd.1 (e ▸ h1)))
        (fun e => h2 (by rw [e, M.flip_flip]; exact hd.2 (e ▸ h1)))
      exact ⟨x, ⟨(hR x).2 h1, by rw [hR, h.flip_apply]; exact h2⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [hR] at h1 h2
      rw [h.flip_apply] at h2
      exact ⟨h1, h2⟩
  have hn : (M.cutDarts R).ncard = (M'.cutDarts R').ncard := by
    rw [hcut, Set.ncard_image_of_injective _ h.injective]
  have hc := forall_reflTransGen_iff M M' _ h.faceMap_surjective R R' hπ hdown hup (hfib R hd)
  have hc' := forall_reflTransGen_iff M M' _ h.faceMap_surjective Rᶜ R'ᶜ hπc hdown hup
    (hfib Rᶜ hdc)
  have hne := nonempty_iff_of_surjective h.faceMap_surjective hπ
  have hne' := nonempty_iff_of_surjective h.faceMap_surjective hπc
  exact ⟨fun H => ⟨hgen.1 H.hasGenus, hne.1 H.nonempty, hne'.1 H.compl_nonempty,
      hc.1 H.connected, hc'.1 H.connected_compl, hn ▸ H.ncard_cutDarts, H.two_le⟩,
    fun H => ⟨hgen.2 H.hasGenus, hne.2 H.nonempty, hne'.2 H.compl_nonempty,
      hc.2 H.connected, hc'.2 H.connected_compl, hn.trans H.ncard_cutDarts, H.two_le⟩⟩

end IsEdgeErasure

namespace IsVertexErasure

/-- The face on the other side of the first edge at the erased vertex is the face of the second
dart. -/
theorem face_flip_left (h : M.IsVertexErasure M' ι d) :
    M.face (M.flip d) = M.face (M.rot d) := by
  rw [M.face_flip_eq, show M.rot.symm d = M.rot d by rw [Equiv.symm_apply_eq, h.rot_rot]]

/-- The face on the other side of the second edge at the erased vertex is the face of the first
dart. -/
theorem face_flip_right (_h : M.IsVertexErasure M' ι d) :
    M.face (M.flip (M.rot d)) = M.face d := by
  rw [M.face_flip_eq, Equiv.symm_apply_apply]

/-- The two sides of an edge after erasing a vertex are the two sides of it before. -/
theorem face_flip_apply (h : M.IsVertexErasure M' ι d) (x : D') :
    M.face (ι (M'.flip x)) = M.face (M.flip (ι x)) := by
  by_cases h1 : ι x = M.flip d
  · rw [h.flip_apply_flip x h1, h1, M.flip_flip, h.face_flip_right]
  by_cases h2 : ι x = M.flip (M.rot d)
  · rw [h.flip_apply_flip_rot x h2, h2, M.flip_flip, h.face_flip_left]
  · rw [h.flip_apply x h1 h2]

/-- Erasing a vertex inside a set of faces or inside its complement keeps face cuts. -/
theorem isFaceCut_iff (h : M.IsVertexErasure M' ι d)
    (hd : M.face d ∈ R ↔ M.face (M.rot d) ∈ R)
    (hR : ∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) : M.IsFaceCut R n ↔ M'.IsFaceCut R' n := by
  have hπ : ∀ f, h.faceEquiv.symm f ∈ R' ↔ f ∈ R := fun f => by
    obtain ⟨x, rfl⟩ := h.exists_face_eq f
    rw [show h.faceEquiv.symm (M.face (ι x)) = M'.face x by
      rw [Equiv.symm_apply_eq, h.faceEquiv_face], hR]
  have hπc : ∀ f, h.faceEquiv.symm f ∈ R'ᶜ ↔ f ∈ Rᶜ := fun f => not_congr (hπ f)
  have heq : ∀ x, h.faceEquiv.symm (M.face (ι x)) = M'.face x := fun x => by
    rw [Equiv.symm_apply_eq, h.faceEquiv_face]
  have hup : ∀ x, ∃ z, h.faceEquiv.symm (M.face z) = M'.face x ∧
      h.faceEquiv.symm (M.face (M.flip z)) = M'.face (M'.flip x) := fun x =>
    ⟨ι x, heq x, by rw [← h.face_flip_apply, heq]⟩
  have hdown : ∀ z, h.faceEquiv.symm (M.face z) = h.faceEquiv.symm (M.face (M.flip z)) ∨
      ∃ x, h.faceEquiv.symm (M.face z) = M'.face x ∧
        h.faceEquiv.symm (M.face (M.flip z)) = M'.face (M'.flip x) := by
    intro z
    right
    have hpair : ∃ x, M.face (ι x) = M.face z ∧ M.face (M.flip (ι x)) = M.face (M.flip z) := by
      by_cases h1 : z = d
      · obtain ⟨x, hx⟩ := h.exists_eq_flip_rot
        exact ⟨x, by rw [hx, h1, h.face_flip_right],
          by rw [hx, h1, M.flip_flip, h.face_flip_left]⟩
      by_cases h2 : z = M.rot d
      · obtain ⟨x, hx⟩ := h.exists_eq_flip
        exact ⟨x, by rw [hx, h2, h.face_flip_left],
          by rw [hx, h2, M.flip_flip, h.face_flip_right]⟩
      obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
      exact ⟨x, rfl, rfl⟩
    obtain ⟨x, h1, h2⟩ := hpair
    exact ⟨x, by rw [← h1, heq], by rw [← h2, ← h.face_flip_apply, heq]⟩
  have hfib : ∀ S : Set F, ∀ f g, h.faceEquiv.symm f = h.faceEquiv.symm g → f ∈ S →
      Relation.ReflTransGen (M.FaceStep S) f g := fun S f g e _ => by
    rw [h.faceEquiv.symm.injective e]
  have hgen : M.HasGenus 0 ↔ M'.HasGenus 0 := by
    obtain ⟨σ, hσ⟩ := h.exists_componentEquiv
    have h1 := connected_iff_of_component M M' ι σ hσ
    simp only [HasGenus, ← and_assoc, h1, h.card_sub_card_add_card]
  have hnot : ∀ z, z = d ∨ z = M.rot d → z ∉ M.cutDarts R := by
    rintro z (rfl | rfl) ⟨h1, h2⟩
    · exact h2 (by rw [h.face_flip_left]; exact hd.1 h1)
    · exact h2 (by rw [h.face_flip_right]; exact hd.2 h1)
  have hcut : M.cutDarts R = ι '' M'.cutDarts R' := by
    ext z
    simp only [cutDarts, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := h.exists_eq (y := z) (fun e => hnot z (Or.inl e) hz)
        (fun e => hnot z (Or.inr e) hz)
      exact ⟨x, ⟨(hR x).2 hz.1, by rw [hR, h.face_flip_apply]; exact hz.2⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [hR] at h1 h2
      rw [h.face_flip_apply] at h2
      exact ⟨h1, h2⟩
  have hn : (M.cutDarts R).ncard = (M'.cutDarts R').ncard := by
    rw [hcut, Set.ncard_image_of_injective _ h.injective]
  have hs := h.faceEquiv.symm.surjective
  have hc := forall_reflTransGen_iff M M' _ hs R R' hπ hdown hup (hfib R)
  have hc' := forall_reflTransGen_iff M M' _ hs Rᶜ R'ᶜ hπc hdown hup (hfib Rᶜ)
  have hne := nonempty_iff_of_surjective hs hπ
  have hne' := nonempty_iff_of_surjective hs hπc
  exact ⟨fun H => ⟨hgen.1 H.hasGenus, hne.1 H.nonempty, hne'.1 H.compl_nonempty,
      hc.1 H.connected, hc'.1 H.connected_compl, hn ▸ H.ncard_cutDarts, H.two_le⟩,
    fun H => ⟨hgen.2 H.hasGenus, hne.2 H.nonempty, hne'.2 H.compl_nonempty,
      hc.2 H.connected, hc'.2 H.connected_compl, hn.trans H.ncard_cutDarts, H.two_le⟩⟩

end IsVertexErasure

end CombinatorialMapB
