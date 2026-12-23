/-
The weight of the regions of the dual of a triangulated bordism.
-/
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Filling
import Canon.Lemmas.FurtherTheory.TrivialRT.DualRegions

/-!
# The regions of the dual of a triangulated bordism

The regions of the dual of a triangulation of a bordism of dimension three are dual to its
vertices.  The weight of a chain of simplices is read off from its greatest member, so that a region
has the symmetric Euler characteristic two, one if it reaches an end.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main results

* `DefectTQFT.BordismTriangulation.simplexWeight_chainCell`: the weight of a chain is that of
  its greatest member;
* `DefectTQFT.BordismTriangulation.regionWeight_dual`: the factor of the insertions in the regions
  of the dual of a bordism.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open DualCells

namespace BordismTriangulation

variable {k : Type u} [Field k] {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- The simplices of the dual of an end consist of the barycentres of simplices of that end. -/
theorem exists_face_of_chainCell_mem_image {τ : OrderedTriangulation X}
    (A : OrbifoldLabels (trivialRTData k)) {M : ℕ}
    (f : Fin τ.toTriangulation.numVertices → Fin M) {c : Finset (Finset (Fin M))}
    (h : chainCell c ∈ (·.image (OrbifoldLabels.endBarycentre f)) ''
      (A.dualObjectComplex τ).faces) {m : Finset (Fin M)} (hm : m ∈ c) :
    ∃ r ∈ τ.toTriangulation.faces, r.image f = m := by
  obtain ⟨u, hu, heq⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu
  change A.dualLabel 1 _ _ u = some x at hx
  rw [OrbifoldLabels.dualLabel] at hx
  split_ifs at hx with hu'
  obtain ⟨a, ha, ham⟩ := mem_image.1 (show barycentreNumber m ∈
      u.image (OrbifoldLabels.endBarycentre f) by
    rw [show u.image _ = chainCell c from heq]
    exact barycentreNumber_mem_chainCell.2 hm)
  exact ⟨_, hu'.1.2.2.1 _ (mem_image_of_mem _ ha), barycentreNumber_inj.1 ham⟩

/-- A chain below the image of a simplex of an end lies in the dual of that end. -/
theorem chainCell_mem_image {τ : OrderedTriangulation X}
    (A : OrbifoldLabels (trivialRTData k)) {M : ℕ}
    (f : Fin τ.toTriangulation.numVertices → Fin M) {c : Finset (Finset (Fin M))}
    (hc : IsChain (· ⊆ ·) (c : Set (Finset (Fin M)))) (hne : c.Nonempty)
    (hmem : ∀ s ∈ c, s.Nonempty) {r : Finset (Fin τ.toTriangulation.numVertices)}
    (hr : r ∈ τ.toTriangulation.faces) (hr3 : r.card ≤ 3) (hsub : ∀ s ∈ c, s ⊆ r.image f) :
    chainCell c ∈ (·.image (OrbifoldLabels.endBarycentre f)) ''
      (A.dualObjectComplex τ).faces := by
  set pre := fun s : Finset (Fin M) => r.filter (f · ∈ s)
  have hpre : ∀ s ∈ c, (pre s).image f = s := fun s hs => by
    ext x
    simp only [pre, mem_image, mem_filter]
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨a, ⟨-, ha⟩, rfl⟩
      exact ha
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 (hsub s hs hx)
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
  refine ⟨chainCell (c.image pre), ?_, ?_⟩
  · have hchain : c.image pre ∈ (barycentricSubdivision
        τ.toTriangulation.complex.toPreAbstractSimplicialComplex).faces := by
      refine ⟨hne.image _, fun s hs => ?_, ?_⟩
      · obtain ⟨s, hs', rfl⟩ := mem_image.1 hs
        exact τ.toTriangulation.down_closed r hr _ (filter_subset _ _)
          (image_nonempty.1 ((hpre s hs').symm ▸ hmem s hs'))
      · rw [coe_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
        exact (hc.total hx hy).imp (fun h => monotone_filter_right r fun _ _ h' => h h')
          fun h => monotone_filter_right r fun _ _ h' => h h'
    have hcard : ∀ s ∈ chainOf τ.toTriangulation.numVertices (chainCell (c.image pre)),
        s.card + 1 ≤ 3 + 1 := fun s hs => by
      rw [chainOf_chainCell] at hs
      obtain ⟨s, -, rfl⟩ := mem_image.1 hs
      exact Nat.add_le_add_right ((card_filter_le _ _).trans hr3) 1
    have hnum : IsNumberedChain τ.toTriangulation.complex.toPreAbstractSimplicialComplex
        (chainCell (c.image pre)) := ⟨fun m hm => by
      obtain ⟨s, -, rfl⟩ := mem_image.1 hm
      rw [vertexSetOf_barycentreNumber], by rwa [chainOf_chainCell]⟩
    change (A.dualLabel 1 _ _ _).isSome
    rw [OrbifoldLabels.dualLabel, if_pos ⟨hnum, hcard⟩]
    rfl
  · change (chainCell (c.image pre)).image _ = _
    rw [chainCell, chainCell, image_image, image_image]
    refine image_congr fun s hs => ?_
    simp only [Function.comp_apply, OrbifoldLabels.endBarycentre, vertexSetOf_barycentreNumber,
      hpre s hs]

variable (t : BordismTriangulation W τ₁ τ₂) (A : OrbifoldLabels (trivialRTData k))

/-- The weight of the simplex of a chain is one if its greatest member lies in an end. -/
theorem simplexWeight_chainCell {c : Finset (Finset (Fin t.toTriangulation.numVertices))}
    (hc : c ∈ (barycentricSubdivision
      t.toTriangulation.complex.toPreAbstractSimplicialComplex).faces)
    {m : Finset (Fin t.toTriangulation.numVertices)} (hm : m ∈ c) (hmax : ∀ s ∈ c, s ⊆ m) :
    open Classical in
    simplexWeight (A.dualObjectComplex τ₁) (A.dualObjectComplex τ₂)
      (OrbifoldLabels.endBarycentre t.inVertex) (OrbifoldLabels.endBarycentre t.outVertex)
      (chainCell c) = if m ∈ t.endFaces then 1 else 2 := by
  classical
  have hmem : ∀ s ∈ c, s.Nonempty := fun s hs =>
    t.toTriangulation.nonempty_of_mem s (hc.2.1 s hs)
  unfold simplexWeight
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · rcases h with h | h <;> obtain ⟨r, hr, rfl⟩ := exists_face_of_chainCell_mem_image A _ h hm
    exacts [Or.inl ⟨r, hr, rfl⟩, Or.inr ⟨r, hr, rfl⟩]
  · have h3 := t.card_le_three_of_mem_endFaces h
    rcases h with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · rw [card_image_of_injective _ t.strictMono_inVertex.injective] at h3
      exact Or.inl (chainCell_mem_image A _ hc.2.2 hc.1 hmem hr h3 hmax)
    · rw [card_image_of_injective _ t.strictMono_outVertex.injective] at h3
      exact Or.inr (chainCell_mem_image A _ hc.2.2 hc.1 hmem hr h3 hmax)

/-- The vertices of a triangulation in the ends are the images of those of the ends. -/
theorem card_filter_singleton_mem_endFaces :
    open Classical in
    (univ.filter fun v => {v} ∈ t.endFaces).card =
      τ₁.toTriangulation.numVertices + τ₂.toTriangulation.numVertices := by
  classical
  have h : univ.filter (fun v => {v} ∈ t.endFaces) =
      univ.image t.inVertex ∪ univ.image t.outVertex := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
      · obtain ⟨a, ha⟩ := τ₁.toTriangulation.nonempty_of_mem r hr
        exact Or.inl ⟨a, mem_singleton.1 (he ▸ mem_image_of_mem _ ha)⟩
      · obtain ⟨a, ha⟩ := τ₂.toTriangulation.nonempty_of_mem r hr
        exact Or.inr ⟨a, mem_singleton.1 (he ▸ mem_image_of_mem _ ha)⟩
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact Or.inl ⟨_, τ₁.toTriangulation.complex.singleton_mem a, image_singleton _ _⟩
      · exact Or.inr ⟨_, τ₂.toTriangulation.complex.singleton_mem a, image_singleton _ _⟩
  rw [h, card_union_of_disjoint (disjoint_left.2 fun v hv hv' => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hv
      obtain ⟨b, -, hb⟩ := mem_image.1 hv'
      exact t.inVertex_ne_outVertex a b hb.symm),
    card_image_of_injective _ t.strictMono_inVertex.injective,
    card_image_of_injective _ t.strictMono_outVertex.injective, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]

/-- The factor of the insertions of the dual: `φ` to twice the number of vertices, less those in
the ends. -/
theorem regionWeight_dual {φ : kˣ} (hA : (A.label 2 : trivialRTLabel k 3) = ULift.up φ)
    (c : GraphChoices (A.dualBordismComplex t)) :
    c.regionWeight (A.dualObjectComplex τ₁) (A.dualObjectComplex τ₂)
      (OrbifoldLabels.endBarycentre t.inVertex) (OrbifoldLabels.endBarycentre t.outVertex) =
    ((φ ^ (2 * (t.toTriangulation.numVertices : ℤ) - τ₁.toTriangulation.numVertices -
      τ₂.toTriangulation.numVertices) : kˣ) : k) := by
  classical
  refine (regionWeight_dualComplex _ hA (fun s hs => t.card_le_four hs)
    (fun m => if m ∈ t.endFaces then 1 else 2)
    (fun d hd m hm hmax => t.simplexWeight_chainCell A hd hm hmax) c).trans ?_
  have hv : ∀ v, ∑ s ∈ univ.filter (fun s => s ∈ t.toTriangulation.faces ∧ v ∈ s),
      (-1 : ℤ) ^ s.card * (if s ∈ t.endFaces then 1 else 2) =
      2 - if {v} ∈ t.endFaces then 1 else 0 := fun v => by
    rw [t.sum_weight_star v]
    split_ifs <;> norm_num
  congr 2
  refine (sum_congr rfl fun v _ => hv v).trans ?_
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_filter, sum_const,
    t.card_filter_singleton_mem_endFaces]
  simp
  ring

end BordismTriangulation

end DefectTQFT

end
