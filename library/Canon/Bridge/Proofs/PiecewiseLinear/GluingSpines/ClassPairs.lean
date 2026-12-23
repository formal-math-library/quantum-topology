/-
The classes of faces on the sides of a spine in a triangulated 3-manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs

/-!
# Thickened spines

Around a triangulated simple polyhedron in a 3-manifold the faces off it fall into classes at
each of its faces: two at a triangle, and at an edge or vertex one for each chamber of the local
model, told apart by the triangles they reach, their outer parts being cells.

## Main definitions and results

* `Canon.GluingSpines.IsClassAt`: a class at a face.
* `Canon.GluingSpines.IsThickened`: the local picture of the classes.
* `Canon.GluingSpines.IsClassAt.existsUnique_superset`: the class at a smaller face.
* `Canon.GluingSpines.bounds_iff_exists_subset`: reaching is containing a side.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The set is the class of a face outside the subcomplex around `s`. -/
def IsClassAt (K : SimplicialComplex ℝ E) (A : Set E) (s : Finset E) (S : Set (Finset E)) : Prop :=
  ∃ σ, IsOuterAt K A s σ ∧ S = outerClass K A s σ

/-- The picture around a triangulated simple polyhedron in a 3-manifold. -/
structure IsThickened (K : SimplicialComplex ℝ E) (c : Finset E → E) (A : Set E) : Prop where
  /-- The complex is finite. -/
  finite : K.faces.Finite
  /-- The set is the full subcomplex on its vertices. -/
  full : fullSet K A = A
  /-- The subcomplex is a triangulated simple polyhedron. -/
  spine : IsSpineComplex (restrict K A)
  /-- A triangle has two sides. -/
  two_sides : ∀ t ∈ (restrict K A).faces, t.card = 3 →
    {S | IsClassAt K A t S}.ncard = 2
  /-- The two sides are in different classes at a smaller face. -/
  sides_ne : ∀ s t, s ∈ (restrict K A).faces → t ∈ (restrict K A).faces → t.card = 3 → s ⊆ t →
    ∀ U S T, IsClassAt K A s U → IsClassAt K A t S → IsClassAt K A t T → S ⊆ U → T ⊆ U → S = T
  /-- A class at an edge reaches two triangles. -/
  edge_pair : ∀ e ∈ (restrict K A).faces, e.card = 2 → ∀ U, IsClassAt K A e U →
    {t | t ∈ trianglesAt spine.finite e ∧ Bounds U t}.ncard = 2
  /-- Every class at a vertex reaches a triangle. -/
  exists_bounds : ∀ q, {q} ∈ (restrict K A).faces → ∀ U, IsClassAt K A {q} U →
    ∃ f ∈ linkEdges spine.finite q, Bounds U (insert q f)
  /-- A class at an inner point of a region reaches every triangle there. -/
  vertex_zero : ∀ q, {q} ∈ (restrict K A).faces → IsSpineLink (linkEdges spine.finite q) 0 →
    ∀ U, IsClassAt K A {q} U → ∀ f ∈ linkEdges spine.finite q, Bounds U (insert q f)
  /-- The classes at a point of a triple line correspond to the arcs they avoid. -/
  vertex_two : ∀ q, {q} ∈ (restrict K A).faces → IsSpineLink (linkEdges spine.finite q) 2 →
    (∀ f ∈ linkEdges spine.finite q, ∃! U, IsClassAt K A {q} U ∧
      ∀ g ∈ linkEdges spine.finite q,
        (Bounds U (insert q g) ↔ ¬ ArcLinked (linkEdges spine.finite q) f g)) ∧
    ∀ U, IsClassAt K A {q} U → ∃ f ∈ linkEdges spine.finite q, ∀ g ∈ linkEdges spine.finite q,
      (Bounds U (insert q g) ↔ ¬ ArcLinked (linkEdges spine.finite q) f g)
  /-- The classes at a vertex correspond to the branch vertices they avoid. -/
  vertex_four : ∀ q, {q} ∈ (restrict K A).faces → IsSpineLink (linkEdges spine.finite q) 4 →
    (∀ b ∈ branchVertices (linkEdges spine.finite q), ∃! U, IsClassAt K A {q} U ∧
      ∀ g ∈ linkEdges spine.finite q,
        (Bounds U (insert q g) ↔ b ∉ arcEnds (linkEdges spine.finite q) g)) ∧
    ∀ U, IsClassAt K A {q} U → ∃ b ∈ branchVertices (linkEdges spine.finite q),
      ∀ g ∈ linkEdges spine.finite q,
        (Bounds U (insert q g) ↔ b ∉ arcEnds (linkEdges spine.finite q) g)
  /-- The outer parts are cells. -/
  cells : ∀ s ∈ (restrict K A).faces, ∀ i : BlockIndex K A, IsClassAt K A s i.1 →
    (s.card = 3 → (chainSet K c i.1).Subsingleton) ∧
      ∀ n, s.card + n = 2 → IsPLCell n (chainSet K c i.1)
        (lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i)

variable {K : SimplicialComplex ℝ E} {A : Set E} {s t σ : Finset E} {S T U : Set (Finset E)}
  {c : Finset E → E}

omit [DecidableEq E] in
/-- A member of a class gives it. -/
theorem IsClassAt.eq_outerClass (h : IsClassAt K A s S) (hσ : σ ∈ S) :
    IsOuterAt K A s σ ∧ S = outerClass K A s σ := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  exact ⟨isOuterAt_of_mem hρ hσ, (outerClass_eq hσ).symm⟩

omit [DecidableEq E] in
/-- A class is not empty. -/
theorem IsClassAt.nonempty (h : IsClassAt K A s S) : S.Nonempty := by
  obtain ⟨σ, -, rfl⟩ := h
  exact ⟨σ, .refl⟩

omit [DecidableEq E] in
/-- Classes at one face with a common member are equal. -/
theorem IsClassAt.eq_of_mem (hS : IsClassAt K A s S) (hT : IsClassAt K A s T) (h : σ ∈ S)
    (h' : σ ∈ T) : S = T :=
  (hS.eq_outerClass h).2.trans (hT.eq_outerClass h').2.symm

omit [DecidableEq E] in
/-- A class lies in just one class at a smaller face. -/
theorem IsClassAt.existsUnique_superset (hS : IsClassAt K A t S) (hst : s ⊆ t) :
    ∃! U, IsClassAt K A s U ∧ S ⊆ U := by
  obtain ⟨σ, hσ, rfl⟩ := hS
  exact ⟨outerClass K A s σ, ⟨⟨σ, hσ.mono hst, rfl⟩, outerClass_subset hst⟩,
    fun U ⟨hU, hsub⟩ ↦ (hU.eq_outerClass (hsub .refl)).2⟩

omit [DecidableEq E] in
/-- A class reaches a larger face when it contains a class there. -/
theorem bounds_iff_exists_subset (hU : IsClassAt K A s U) (hst : s ⊆ t) :
    Bounds U t ↔ ∃ S, IsClassAt K A t S ∧ S ⊆ U := by
  constructor
  · rintro ⟨σ, hσ, htσ⟩
    obtain ⟨⟨hσK, -, hσA⟩, rfl⟩ := hU.eq_outerClass hσ
    exact ⟨_, ⟨σ, ⟨hσK, htσ, hσA⟩, rfl⟩, outerClass_subset hst⟩
  · rintro ⟨S, hS, hSU⟩
    obtain ⟨σ, hσ⟩ := hS.nonempty
    exact ⟨σ, hSU hσ, (hS.eq_outerClass hσ).1.2.1⟩

omit [DecidableEq E] in
/-- The class of an outer part. -/
theorem isOuter_iff : IsOuter K A S ↔ ∃ s ∈ (restrict K A).faces, IsClassAt K A s S := by
  constructor
  · rintro ⟨s, σ, hs, hsA, hσ, rfl⟩
    exact ⟨s, ⟨hs, hsA⟩, σ, hσ, rfl⟩
  · rintro ⟨s, ⟨hs, hsA⟩, σ, hσ, rfl⟩
    exact ⟨s, σ, hs, hsA, hσ, rfl⟩

omit [DecidableEq E] in
/-- The face of a class is determined by it. -/
theorem IsClassAt.face_eq (hS : IsClassAt K A s S) (hT : IsClassAt K A t S)
    (hsA : ↑s ⊆ A) (htA : ↑t ⊆ A) : s = t := by
  classical
  have key : ∀ {s t : Finset E}, IsClassAt K A s S → IsClassAt K A t S → ↑s ⊆ A → ↑t ⊆ A →
      t ⊆ s := by
    intro s t hS hT hsA htA
    obtain ⟨σ, hσ, rfl⟩ := hS
    obtain ⟨τ, hτ, hτs⟩ := exists_mem_outerClass_filter hsA hσ
    exact fun v hv ↦ hτs ▸ Finset.mem_filter.2 ⟨(hT.eq_outerClass hτ).1.2.1 hv, htA hv⟩
  exact (key hT hS htA hsA).antisymm (key hS hT hsA htA)

end Canon.GluingSpines
