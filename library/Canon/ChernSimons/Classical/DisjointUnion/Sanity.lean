/-
Tests of disjoint unions of bordered fields.
-/
import Canon.ChernSimons.Classical.BorderedField.Sanity
import Canon.ChernSimons.Classical.BorderedField.Witnesses.Discs
import Canon.ChernSimons.Classical.DisjointUnion
import Canon.Lemmas.FurtherTheory.ChernSimons.BorderedUnion
import Canon.Lemmas.FurtherTheory.ChernSimons.UnionExists

/-!
# Tests of disjoint unions of bordered fields

* For any Lie group the product field on two discs is the disjoint union of two copies of that on
  one. Every two bordered fields have a disjoint union.
* Every point of the total space comes from exactly one of the two fields; the boundary is the
  oriented sum of the boundaries of the two in exactly one way, with their sections.
* A connected surface is not divided, so that one disc is no union of two. With an empty part, a
  disjoint union is an isomorphism.
* A disjoint union is determined by its parts up to exactly one isomorphism that respects them; it
  can be taken in either order, and three fields can be grouped in either way.
* The maps of the parts are maps of fields with complementary images, and two such maps make up a
  disjoint union.
* Reversing all orientations twice gives a disjoint union back.
-/

namespace FurtherTheory.DisjointUnionSanity

noncomputable section

open Set Function TopologicalSpace ChernSimons ChernSimons.TrivialisedFields
open FurtherTheory.BorderedField
open scoped Manifold ContDiff

section Discs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]

/-- The product field on two discs is the disjoint union of two copies of that on one. -/
def twoDiscs : DisjointUnion (disc I G) (disc I G) (discs I G) where
  leftPart := clopenImage isLocalDiffeomorph_inl_inr.1
  rightPart := clopenImage isLocalDiffeomorph_inl_inr.2
  isCompl := isCompl_clopenImage _ _ isCompl_range_inl_range_inr
  left := diffeomorphClopenImage _ Sum.inl_injective
  right := diffeomorphClopenImage _ Sum.inr_injective
  preserves_left := Manifold.Orientation.preserves_inl _ _
  preserves_right := Manifold.Orientation.preserves_inr _ _
  mapLeft := Prod.map Sum.inl id
  mapRight := Prod.map Sum.inr id
  mapLeft_mem := (leftDisc I G).mem_connectionMaps
  mapRight_mem := (rightDisc I G).mem_connectionMaps
  proj_mapLeft _ := rfl
  proj_mapRight _ := rfl
  image_boundarySection := by
    rw [← range_comp, ← range_comp, ← Sum.elim_range]
    congr 1
    ext (x | x) <;> rfl

end Discs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W₁ W₂ W₃ V V' W W₁' W₂' W' : BorderedField I G}

/-- Every two bordered fields have a disjoint union. -/
theorem exists_union (W₁ W₂ : BorderedField I G) : ∃ W, Nonempty (DisjointUnion W₁ W₂ W) :=
  exists_disjointUnion W₁ W₂

/-- Every point of the total space comes from exactly one of the two total spaces. -/
theorem bijective_total (u : DisjointUnion W₁ W₂ W) :
    Bijective (Sum.elim u.mapLeft u.mapRight) :=
  u.bijective_sumElim

/-- The boundary of the union is the oriented sum of the boundaries of the two parts, with their
sections. -/
theorem exists_circles (u : DisjointUnion W₁ W₂ W) :
    ∃ Φ : (W₁.circles.carrier ⊕ W₂.circles.carrier) ≃ₘ⟮𝓡 1, 𝓡 1⟯ W.circles.carrier,
      (W₁.circles.orientation.sum W₂.circles.orientation).Preserves W.circles.orientation Φ ∧
        (∀ x, W.boundarySection (Φ (Sum.inl x)) = u.mapLeft (W₁.boundarySection x)) ∧
        ∀ x, W.boundarySection (Φ (Sum.inr x)) = u.mapRight (W₂.boundarySection x) :=
  let ⟨Φ, ho, hs⟩ := u.exists_circles
  ⟨Φ, ho, fun x => congrFun hs (Sum.inl x), fun x => congrFun hs (Sum.inr x)⟩

/-- There is exactly one such identification of the boundaries: the one over the maps of the
surfaces. -/
theorem existsUnique_circles (u : DisjointUnion W₁ W₂ W) :
    ∃! Φ : (W₁.circles.carrier ⊕ W₂.circles.carrier) ≃ₘ⟮𝓡 1, 𝓡 1⟯ W.circles.carrier,
      (∀ x, W.incl (Φ (Sum.inl x)) = u.left (W₁.incl x)) ∧
        ∀ x, W.incl (Φ (Sum.inr x)) = u.right (W₂.incl x) := by
  obtain ⟨Φ, -, h₁, h₂⟩ := exists_circles u
  refine ⟨Φ, ⟨fun x => ?_, fun x => ?_⟩, fun Ψ hΨ => Diffeomorph.ext fun x => W.injective_incl ?_⟩
  · rw [← W.proj_boundarySection, h₁, u.proj_mapLeft, W₁.proj_boundarySection]
  · rw [← W.proj_boundarySection, h₂, u.proj_mapRight, W₂.proj_boundarySection]
  · rw [← W.proj_boundarySection (Φ x)]
    rcases x with x | x
    · rw [hΨ.1, h₁, u.proj_mapLeft, W₁.proj_boundarySection]
    · rw [hΨ.2, h₂, u.proj_mapRight, W₂.proj_boundarySection]

/-- A connected surface is not divided: one of the two parts is empty. -/
theorem isEmpty_or_isEmpty [PreconnectedSpace W.carrier] (u : DisjointUnion W₁ W₂ W) :
    IsEmpty W₁.carrier ∨ IsEmpty W₂.carrier := by
  by_contra! h
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := h
  have hl := u.leftPart.isClopen.eq_univ ⟨_, (u.left x).2⟩
  have hr := u.rightPart.isClopen.eq_univ ⟨_, (u.right y).2⟩
  have hd := u.isUnion.1.disjoint
  rw [u.range_left, show range u.homRight.base = u.rightPart from u.swap.range_left, hl, hr] at hd
  exact disjoint_left.1 hd (mem_univ (u.left x : W.carrier)) (mem_univ _)

/-- The field on one disc is no disjoint union of two fields on discs. -/
theorem isEmpty_disc [IsTopologicalGroup G] :
    IsEmpty (DisjointUnion (disc I G) (disc I G) (disc I G)) := by
  have : PreconnectedSpace (Manifold.ClosedBall 2) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  refine ⟨fun u => ?_⟩
  rcases isEmpty_or_isEmpty u with h | h <;> exact h.elim ⟨0, by simp⟩

/-- When the second part is empty the first is isomorphic to the union. -/
theorem exists_iso_left [IsEmpty W₂.carrier] (u : DisjointUnion W₁ W₂ W) :
    ∃ g : W₁.Iso W, g.map = u.mapLeft := by
  obtain ⟨g, -, hg⟩ := exists_iso_of_surjective u.homLeft fun y => by
    obtain ⟨x | x, hx⟩ := u.bijective_sumElim_base.2 y
    exacts [⟨x, hx⟩, isEmptyElim x]
  exact ⟨g, hg⟩

/-- When the first part is empty the second is isomorphic to the union. -/
theorem exists_iso_right [IsEmpty W₁.carrier] (u : DisjointUnion W₁ W₂ W) :
    ∃ g : W₂.Iso W, g.map = u.mapRight :=
  exists_iso_left u.swap

/-- An isomorphism is a disjoint union with an empty part. -/
theorem exists_of_iso [IsEmpty W₂.carrier] (g : W₁.Iso W) :
    ∃ u : DisjointUnion W₁ W₂ W, u.mapLeft = g.map := by
  have : IsEmpty W₂.bundle.E := ⟨fun q => isEmptyElim (W₂.bundle.proj q)⟩
  have : IsEmpty W₂.circles.carrier := ⟨fun x => isEmptyElim (W₂.incl x)⟩
  let e : W₂.Hom W :=
    { base := isEmptyElim
      contMDiff_base := isEmptyElim
      injective_base := isEmptyElim
      preserves := isEmptyElim
      map := isEmptyElim
      mem_connectionMaps := ⟨isEmptyElim, fun _ => isEmptyElim, isEmptyElim⟩
      proj_map := isEmptyElim
      map_boundarySection := isEmptyElim }
  have h : ChernSimons.BorderedField.IsUnion (isoHom g) e := by
    refine ChernSimons.BorderedField.isUnion_of_isCompl _ _ ?_
    rw [show range (isoHom g).base = univ from g.base.surjective.range_eq, range_eq_empty]
    exact isCompl_top_bot
  exact ⟨.ofIsUnion h, rfl⟩

/-- Isomorphisms of the two parts make up exactly one isomorphism of the disjoint unions. -/
theorem existsUnique_iso (u : DisjointUnion W₁ W₂ W) (u' : DisjointUnion W₁' W₂' W')
    (g₁ : W₁.Iso W₁') (g₂ : W₂.Iso W₂') :
    ∃! g : W.Iso W', (∀ q, g.map (u.mapLeft q) = u'.mapLeft (g₁.map q)) ∧
      ∀ q, g.map (u.mapRight q) = u'.mapRight (g₂.map q) := by
  simpa only [funext_iff, comp_apply] using u.existsUnique_iso u' g₁ g₂

/-- The two fields can be taken in the other order. -/
theorem exists_swap (u : DisjointUnion W₁ W₂ W) :
    ∃ v : DisjointUnion W₂ W₁ W, v.mapLeft = u.mapRight ∧ v.mapRight = u.mapLeft :=
  ⟨u.swap, rfl, rfl⟩

/-- Three fields can be grouped in either way. -/
theorem exists_assoc (u : DisjointUnion W₁ W₂ V) (v : DisjointUnion V W₃ W)
    (u' : DisjointUnion W₂ W₃ V') :
    ∃ v' : DisjointUnion W₁ V' W, (∀ q, v'.mapLeft q = v.mapLeft (u.mapLeft q)) ∧
      (∀ q, v'.mapRight (u'.mapLeft q) = v.mapLeft (u.mapRight q)) ∧
      ∀ q, v'.mapRight (u'.mapRight q) = v.mapRight q := by
  simpa only [funext_iff, comp_apply] using u.exists_assoc v u'

/-- A disjoint union is the same as two maps of fields with complementary images. -/
theorem exists_iff_isUnion (ψ₁ : W₁.bundle.E → W.bundle.E) (ψ₂ : W₂.bundle.E → W.bundle.E) :
    (∃ u : DisjointUnion W₁ W₂ W, u.mapLeft = ψ₁ ∧ u.mapRight = ψ₂) ↔
      ∃ (h₁ : W₁.Hom W) (h₂ : W₂.Hom W), ChernSimons.BorderedField.IsUnion h₁ h₂ ∧
        h₁.map = ψ₁ ∧ h₂.map = ψ₂ :=
  ⟨fun ⟨u, e₁, e₂⟩ => ⟨u.homLeft, u.homRight, u.isUnion, e₁, e₂⟩,
    fun ⟨_, _, h, e₁, e₂⟩ => ⟨.ofIsUnion h, e₁, e₂⟩⟩

/-- On closed surfaces these are the disjoint unions of fields without boundary. -/
theorem exists_iff_isUnion_closed {S₁ S₂ S : SurfaceField I G} (ψ₁ : S₁.bundle.E → S.bundle.E)
    (ψ₂ : S₂.bundle.E → S.bundle.E) :
    (∃ u : DisjointUnion S₁.toBordered S₂.toBordered S.toBordered,
      u.mapLeft = ψ₁ ∧ u.mapRight = ψ₂) ↔
      ∃ (h₁ : S₁.Hom S) (h₂ : S₂.Hom S), SurfaceField.IsUnion h₁ h₂ ∧ h₁.map = ψ₁ ∧
        h₂.map = ψ₂ := by
  let up : ∀ {S' : SurfaceField I G}, S'.Hom S → S'.toBordered.Hom S.toBordered := fun h =>
    { base := h.base
      contMDiff_base := h.contMDiff_base
      injective_base := h.injective_base
      preserves := h.preserves
      map := h.map
      mem_connectionMaps := h.mem_connectionMaps
      proj_map := h.proj_map
      map_boundarySection := fun x => isEmptyElim x }
  let down : ∀ {S' : SurfaceField I G}, S'.toBordered.Hom S.toBordered → S'.Hom S := fun h =>
    { base := h.base
      contMDiff_base := h.contMDiff_base
      injective_base := h.injective_base
      preserves := h.preserves
      map := h.map
      mem_connectionMaps := h.mem_connectionMaps
      proj_map := h.proj_map }
  refine (exists_iff_isUnion (W₁ := S₁.toBordered) (W₂ := S₂.toBordered) (W := S.toBordered)
    ψ₁ ψ₂).trans ⟨?_, ?_⟩
  · exact fun ⟨h₁, h₂, h, e₁, e₂⟩ => ⟨down h₁, down h₂, h.1, e₁, e₂⟩
  · exact fun ⟨h₁, h₂, h, e₁, e₂⟩ => ⟨up h₁, up h₂,
      ChernSimons.BorderedField.isUnion_of_isCompl _ _ h, e₁, e₂⟩

/-- Disjoint unions of equal fields with the same data are equal. -/
theorem union_heq {V₁ V₂ V : BorderedField I G} (e₁ : W₁ = V₁) (e₂ : W₂ = V₂) (e : W = V)
    (u : DisjointUnion W₁ W₂ W) (v : DisjointUnion V₁ V₂ V) (hl : HEq u.leftPart v.leftPart)
    (hr : HEq u.rightPart v.rightPart) (hl' : HEq u.left v.left) (hr' : HEq u.right v.right)
    (hm : HEq u.mapLeft v.mapLeft) (hm' : HEq u.mapRight v.mapRight) : HEq u v := by
  subst e₁ e₂ e
  cases u
  cases v
  cases hl
  cases hr
  cases hl'
  cases hr'
  cases hm
  cases hm'
  rfl

/-- Reversing all orientations twice gives a disjoint union back. -/
theorem reverse_reverse (u : DisjointUnion W₁ W₂ W) : HEq u.reverse.reverse u :=
  union_heq (BorderedFieldSanity.reverse_reverse_eq W₁) (BorderedFieldSanity.reverse_reverse_eq W₂)
    (BorderedFieldSanity.reverse_reverse_eq W) _ _ HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end

end FurtherTheory.DisjointUnionSanity
