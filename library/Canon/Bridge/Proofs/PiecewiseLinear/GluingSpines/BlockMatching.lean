/-
Matched classes around isomorphic spines give matched neighbourhoods.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassPairs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GraphImage

/-!
# Matching thickened spines

A simplicial isomorphism of two thickened spines, together with bijections of the classes at
corresponding faces compatible with inclusions, matches the blocks and the outer parts, which are
points or cells of the same dimensions.  So the neighbourhoods made of the blocks are matched by a
piecewise affine bijection that carries one spine to the other and centres to centres.

## Main results

* `Canon.GluingSpines.IsThickened.exists_bijection`: the matching.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {A : Set E} {s t : Finset E} {S U : Set (Finset E)}

omit [DecidableEq E] in
/-- A block is contained in another when the face of that one is contained in its face. -/
theorem blockFaces_subset_iff (ht : t ∈ K.faces) :
    blockFaces K t ⊆ blockFaces K s ↔ s ⊆ t :=
  ⟨fun h ↦ (h (self_mem_blockFaces ht)).2, fun h _ hσ ↦ ⟨hσ.1, h.trans hσ.2⟩⟩

omit [DecidableEq E] in
/-- A class is contained in the blocks of the faces in its face only. -/
theorem IsClassAt.subset_blockFaces_iff (hS : IsClassAt K A t S) (hsA : ↑s ⊆ A) (htA : ↑t ⊆ A) :
    S ⊆ blockFaces K s ↔ s ⊆ t := by
  classical
  constructor
  · intro h v hv
    obtain ⟨σ, hσ, rfl⟩ := hS
    obtain ⟨τ, hτ, hτt⟩ := exists_mem_outerClass_filter htA hσ
    exact hτt ▸ Finset.mem_filter.2 ⟨(h hτ).2 hv, hsA hv⟩
  · exact fun h σ hσ ↦ ⟨(hS.eq_outerClass hσ).1.1, h.trans (hS.eq_outerClass hσ).1.2.1⟩

omit [DecidableEq E] in
/-- A class contains no block. -/
theorem IsClassAt.not_blockFaces_subset (hS : IsClassAt K A s S) (ht : t ∈ K.faces)
    (htA : ↑t ⊆ A) : ¬ blockFaces K t ⊆ S :=
  fun h ↦ (hS.eq_outerClass (h (self_mem_blockFaces ht))).1.2.2 htA

omit [DecidableEq E] in
/-- A class contained in a class at another face is at a larger face. -/
theorem IsClassAt.face_subset (hS : IsClassAt K A t S) (hU : IsClassAt K A s U) (hsA : ↑s ⊆ A)
    (htA : ↑t ⊆ A) (h : S ⊆ U) : s ⊆ t :=
  (hS.subset_blockFaces_iff hsA htA).1 fun _ hσ ↦
    ⟨(hS.eq_outerClass hσ).1.1, (hU.eq_outerClass (h hσ)).1.2.1⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K' : SimplicialComplex ℝ F} {A' : Set F}

omit [DecidableEq E] in
/-- Bijections of the classes at corresponding faces of two full subcomplexes, compatible with
inclusions, match the blocks and outer parts. -/
theorem exists_orderIso_blockIndex {φ : E → F}
    (hφ : IsVertexIso φ (restrict K A) (restrict K' A'))
    (ψ : Finset E → Set (Finset E) → Set (Finset F))
    (hψ : ∀ s ∈ (restrict K A).faces,
      BijOn (ψ s) {S | IsClassAt K A s S} {S | IsClassAt K' A' (s.image φ) S})
    (hmono : ∀ s ∈ (restrict K A).faces, ∀ t ∈ (restrict K A).faces, s ⊆ t → ∀ S U,
      IsClassAt K A t S → IsClassAt K A s U → S ⊆ U → ψ t S ⊆ ψ s U) :
    ∃ e : BlockIndex K A ≃o BlockIndex K' A',
      (∀ i : BlockIndex K A, IsBlock K A i.1 ↔ IsBlock K' A' (e i).1) ∧
      (∀ (i : BlockIndex K A) (s : Finset E), s ∈ (restrict K A).faces → IsClassAt K A s i.1 →
        IsClassAt K' A' (s.image φ) (e i).1) ∧
      ∀ (i : BlockIndex K A) (s : Finset E), s ∈ (restrict K A).faces → i.1 = blockFaces K s →
        (e i).1 = blockFaces K' (s.image φ) := by
  classical
  set L := restrict K A
  set L' := restrict K' A'
  have himg {s} := hφ.image_mem (s := s)
  have hsub {s t} := hφ.image_subset_iff (s := s) (t := t)
  -- the face of a member
  have hdata : ∀ i : BlockIndex K A, ∃ s ∈ L.faces, i.1 = blockFaces K s ∨ IsClassAt K A s i.1 := by
    intro i
    obtain ⟨s, hs, hsA, hi⟩ | h := i.2
    · exact ⟨s, ⟨hs, hsA⟩, .inl hi⟩
    · obtain ⟨s, hs, h⟩ := isOuter_iff.1 h
      exact ⟨s, hs, .inr h⟩
  choose face hface hkind using hdata
  let f : BlockIndex K A → Set (Finset F) := fun i ↦
    if i.1 = blockFaces K (face i) then blockFaces K' ((face i).image φ) else ψ (face i) i.1
  have hclass : ∀ i : BlockIndex K A, i.1 ≠ blockFaces K (face i) →
      IsClassAt K A (face i) i.1 ∧ f i = ψ (face i) i.1 ∧
        IsClassAt K' A' ((face i).image φ) (f i) := fun i h ↦ by
    have hc := (hkind i).resolve_left h
    have hf : f i = ψ (face i) i.1 := if_neg h
    exact ⟨hc, hf, hf ▸ (hψ _ (hface i)).mapsTo hc⟩
  have hmem : ∀ i, IsBlock K' A' (f i) ∨ IsOuter K' A' (f i) := fun i ↦ by
    by_cases h : i.1 = blockFaces K (face i)
    · exact .inl ⟨_, (himg (hface i)).1, (himg (hface i)).2, if_pos h⟩
    · exact .inr (isOuter_iff.2 ⟨_, himg (hface i), (hclass i h).2.2⟩)
  let g : BlockIndex K A → BlockIndex K' A' := fun i ↦ ⟨f i, hmem i⟩
  have hle : ∀ i j, g i ≤ g j ↔ i ≤ j := by
    intro i j
    show f i ⊆ f j ↔ i.1 ⊆ j.1
    obtain ⟨hsK, hsA⟩ := hface i
    obtain ⟨htK, htA⟩ := hface j
    obtain ⟨hsK', hsA'⟩ := himg (hface i)
    obtain ⟨htK', htA'⟩ := himg (hface j)
    by_cases hi : i.1 = blockFaces K (face i) <;> by_cases hj : j.1 = blockFaces K (face j)
    · rw [show f i = _ from if_pos hi, show f j = _ from if_pos hj, hi, hj,
        blockFaces_subset_iff hsK', blockFaces_subset_iff hsK, hsub (hface j) (hface i)]
    · rw [show f i = _ from if_pos hi, hi]
      exact iff_of_false ((hclass j hj).2.2.not_blockFaces_subset hsK' hsA')
        ((hclass j hj).1.not_blockFaces_subset hsK hsA)
    · rw [show f j = _ from if_pos hj, hj, (hclass i hi).2.2.subset_blockFaces_iff htA' hsA',
        (hclass i hi).1.subset_blockFaces_iff htA hsA, hsub (hface j) (hface i)]
    · obtain ⟨hS, hfi, hS'⟩ := hclass i hi
      obtain ⟨hU, hfj, hU'⟩ := hclass j hj
      constructor
      · intro h
        have hts : face j ⊆ face i :=
          (hsub (hface j) (hface i)).1 (hS'.face_subset hU' htA' hsA' h)
        obtain ⟨U₁, ⟨hU₁, hle₁⟩, -⟩ := hS.existsUnique_superset hts
        have : ψ (face j) U₁ = ψ (face j) j.1 :=
          (hS'.existsUnique_superset ((hsub (hface j) (hface i)).2 hts)).unique
            ⟨(hψ _ (hface j)).mapsTo hU₁, hfi.trans_subset
              (hmono _ (hface j) _ (hface i) hts _ _ hS hU₁ hle₁)⟩
            ⟨hfj ▸ hU', hfj ▸ h⟩
        exact (hψ _ (hface j)).injOn hU₁ hU this ▸ hle₁
      · intro h
        rw [hfi, hfj]
        exact hmono _ (hface j) _ (hface i) (hS.face_subset hU htA hsA h) _ _ hS hU h
  have hsurj : Function.Surjective g := by
    intro j
    obtain ⟨s', hs', hs'A, hj⟩ | h := j.2
    · obtain ⟨s, hs, rfl⟩ := hφ.faces_eq.subset (⟨hs', hs'A⟩ : s' ∈ L'.faces)
      set i : BlockIndex K A := ⟨blockFaces K s, .inl ⟨s, hs.1, hs.2, rfl⟩⟩
      refine ⟨i, Subtype.ext ?_⟩
      obtain h | h := hkind i
      · have : face i = s := ((blockFaces_subset_iff hs.1).1 h.subset).antisymm
          ((blockFaces_subset_iff (hface i).1).1 h.superset)
        show f i = j.1
        rw [show f i = _ from if_pos h, this, hj]
      · exact absurd subset_rfl (h.not_blockFaces_subset hs.1 hs.2)
    · obtain ⟨s', hs', hjc⟩ := isOuter_iff.1 h
      obtain ⟨s, hs, rfl⟩ := hφ.faces_eq.subset hs'
      obtain ⟨S, hS, hSj⟩ := (hψ s hs).surjOn hjc
      set i : BlockIndex K A := ⟨S, .inr (isOuter_iff.2 ⟨s, hs, hS⟩)⟩
      have hne : i.1 ≠ blockFaces K (face i) := fun h ↦
        IsClassAt.not_blockFaces_subset hS (hface i).1 (hface i).2 h.superset
      have : face i = s := (hclass i hne).1.face_eq hS (hface i).2 hs.2
      exact ⟨i, Subtype.ext (by
        show f i = j.1
        rw [(hclass i hne).2.1, this]; exact hSj)⟩
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff g hle) hsurj, fun i ↦ ⟨fun hb ↦ ?_,
    fun hb ↦ ?_⟩, fun i s hs hS ↦ ?_, fun i s hs hi ↦ ?_⟩
  · show IsBlock K' A' (f i)
    have h : i.1 = blockFaces K (face i) := by
      by_contra h
      exact hb.not_isOuter (isOuter_iff.2 ⟨_, hface i, (hclass i h).1⟩)
    exact ⟨_, (himg (hface i)).1, (himg (hface i)).2, if_pos h⟩
  · change IsBlock K' A' (f i) at hb
    by_contra hno
    have h : i.1 ≠ blockFaces K (face i) := fun h ↦ hno ⟨_, (hface i).1, (hface i).2, h⟩
    exact hb.not_isOuter (isOuter_iff.2 ⟨_, himg (hface i), (hclass i h).2.2⟩)
  · show IsClassAt K' A' (s.image φ) (f i)
    have h : i.1 ≠ blockFaces K (face i) := fun h ↦
      hS.not_blockFaces_subset (hface i).1 (hface i).2 h.superset
    rw [← (hclass i h).1.face_eq hS (hface i).2 hs.2]
    exact (hclass i h).2.2
  · show f i = _
    have h : i.1 = blockFaces K (face i) := (hkind i).resolve_right fun h ↦
      h.not_blockFaces_subset hs.1 hs.2 hi.superset
    have : face i = s := ((blockFaces_subset_iff hs.1).1 (hi.superset.trans h.subset)).antisymm
      ((blockFaces_subset_iff (hface i).1).1 (h.superset.trans hi.subset))
    rw [show f i = _ from if_pos h, this]

/-- **Thickened spines with matched classes have matched neighbourhoods.** -/
theorem IsThickened.exists_bijection [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {c : Finset E → E} {c' : Finset F → F} (hT : IsThickened K c A)
    (hT' : IsThickened K' c' A') (hc : IsCentreMap K c) (hc' : IsCentreMap K' c') {φ : E → F}
    (hφ : IsVertexIso φ (restrict K A) (restrict K' A'))
    (ψ : Finset E → Set (Finset E) → Set (Finset F))
    (hψ : ∀ s ∈ (restrict K A).faces,
      BijOn (ψ s) {S | IsClassAt K A s S} {S | IsClassAt K' A' (s.image φ) S})
    (hmono : ∀ s ∈ (restrict K A).faces, ∀ t ∈ (restrict K A).faces, s ⊆ t → ∀ S U,
      IsClassAt K A t S → IsClassAt K A s U → S ⊆ U → ψ t S ⊆ ψ s U) :
    ∃ g, IsPiecewiseAffineBijOn g (⋃ i : BlockIndex K A, chainSet K c i.1)
        (⋃ i : BlockIndex K' A', chainSet K' c' i.1) ∧ g '' A = A' ∧
      ∀ s ∈ (restrict K A).faces, g (c s) = c' (s.image φ) := by
  classical
  obtain ⟨e, hblock, hclass, hface⟩ := exists_orderIso_blockIndex hφ ψ hψ hmono
  obtain ⟨g, hg, -, himg, hcentre⟩ := exists_blocksBijection hT.finite hT'.finite hc hc' e hblock
    fun i hi ↦ by
      obtain ⟨s, hs, hS⟩ := isOuter_iff.1 hi
      have hS' := hclass i s hs hS
      have hs' := hφ.image_mem hs
      have hcard := hφ.card_image hs
      have h₁ := hT.cells s hs i hS
      have h₂ := hT'.cells _ hs' (e i) hS'
      have hle := hT.spine.card_le s hs
      have hpos := ((restrict K A).nonempty_of_mem_faces hs).card_pos
      obtain h | h : s.card = 3 ∨ s.card + (2 - s.card) = 2 := by omega
      · exact .inl ⟨h₁.1 h, h₂.1 (hcard.trans h)⟩
      · exact .inr ⟨2 - s.card, h₁.2 _ h, h₂.2 _ (by rw [hcard]; exact h)⟩
  refine ⟨g, hg, by rwa [hT.full, hT'.full] at himg, fun s hs ↦ ?_⟩
  exact hcentre ⟨blockFaces K s, .inl ⟨s, hs.1, hs.2, rfl⟩⟩ s _ rfl (hface _ s hs rfl) hs.1 hs.2
    (hφ.image_mem hs).1 (hφ.image_mem hs).2

end Canon.GluingSpines
