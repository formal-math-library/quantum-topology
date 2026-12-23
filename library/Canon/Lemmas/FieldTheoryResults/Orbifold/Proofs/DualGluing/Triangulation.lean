/-
Triangulations of glued bordisms made of triangulations of the pieces.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.Operations

/-!
# Triangulated bordisms glued along a common end

Two triangulated bordisms with full ends and a common triangulated end glue to a triangulated
bordism.  Its simplices of each dimension are those of the pieces, and the only ones in both are
those of the common end.

## Main definitions

* `FieldTheoryResults.Orbifold.IsGluedTriangulation`: a triangulation made of two.

## Main results

* `FieldTheoryResults.Orbifold.exists_isGluedTriangulation`: such triangulations exist.
* `FieldTheoryResults.Orbifold.IsGluedTriangulation.image_eq_image_iff`: the common simplices.
* `FieldTheoryResults.Orbifold.IsGluedTriangulation.simplexCases`: every simplex comes from a piece.
-/

open Function
open scoped Manifold ContDiff
open DefectTQFT

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {m : ℕ} {X Y Z : BordismB.ClosedOrientedManifold m} {W₁ : BordismB X Y}
  {W₂ : BordismB Y Z} {W : BordismB X Z} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} {τ₃ : OrderedTriangulation Z}

/-- The triangulation `t` of a glued bordism is made of `t₁` and `t₂`, whose ends are full, by
the maps `g₁` and `g₂` of their vertices over the maps `j₁` and `j₂` of the bordisms. -/
structure IsGluedTriangulation (j₁ : W₁.carrier → W.carrier) (j₂ : W₂.carrier → W.carrier)
    (t₁ : BordismTriangulation W₁ τ₁ τ₂) (t₂ : BordismTriangulation W₂ τ₂ τ₃)
    (t : BordismTriangulation W τ₁ τ₃)
    (g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
    (g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices) : Prop where
  /-- The ends of the first piece are full. -/
  isFull_left : t₁.IsFull
  /-- The ends of the second piece are full. -/
  isFull_right : t₂.IsFull
  /-- The ends of the glued triangulation are full. -/
  isFull : t.IsFull
  /-- The vertices and simplices are amalgamated along the common end. -/
  isAmalgam : TriangulationB.IsAmalgam t.toTriangulation j₁ j₂ t₁.outVertex t₂.inVertex g₁ g₂
  /-- The incoming vertices are those of the first piece. -/
  inVertex_eq : t.inVertex = g₁ ∘ t₁.inVertex
  /-- The outgoing vertices are those of the second piece. -/
  outVertex_eq : t.outVertex = g₂ ∘ t₂.outVertex
  /-- The signs on the first piece are its own. -/
  sign_left : ∀ (s : t₁.toTriangulation.Simplex (m + 1)) (s' : t.toTriangulation.Simplex (m + 1)),
    s'.1 = s.1.image g₁ → t.sign s' = t₁.sign s
  /-- The signs on the second piece are its own. -/
  sign_right : ∀ (s : t₂.toTriangulation.Simplex (m + 1))
    (s' : t.toTriangulation.Simplex (m + 1)), s'.1 = s.1.image g₂ → t.sign s' = t₂.sign s

/-- **Two triangulated bordisms with full ends glue.** -/
theorem exists_isGluedTriangulation {j₁ : W₁.carrier → W.carrier}
    {j₂ : W₂.carrier → W.carrier} (hG : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
    (h₁ : t₁.IsFull) (h₂ : t₂.IsFull) :
    ∃ t g₁ g₂, IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂ := by
  obtain ⟨t, g₁, g₂, hf, hA, hi, ho, hl, hr⟩ :=
    BordismTriangulation.exists_glue hG h₁ h₂
  exact ⟨t, g₁, g₂, h₁, h₂, hf, hA, hi, ho, hl, hr⟩

namespace IsGluedTriangulation

variable {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {t : BordismTriangulation W τ₁ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (h : IsGluedTriangulation j₁ j₂ t₁ t₂ t g₁ g₂)
include h

/-- A set of vertices of the common end, in the first piece and in the second. -/
theorem image_image_eq (e : Finset (Fin τ₂.toTriangulation.numVertices)) :
    (e.image t₁.outVertex).image g₁ = (e.image t₂.inVertex).image g₂ := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun u _ => h.isAmalgam.comm u

/-- Sets of vertices of the two pieces with one image are those of one set of the common end. -/
theorem image_eq_image_iff {a : Finset (Fin t₁.toTriangulation.numVertices)}
    {b : Finset (Fin t₂.toTriangulation.numVertices)} :
    a.image g₁ = b.image g₂ ↔
      ∃ e : Finset (Fin τ₂.toTriangulation.numVertices),
        e.image t₁.outVertex = a ∧ e.image t₂.inVertex = b := by
  classical
  refine ⟨fun he => ?_, ?_⟩
  · refine ⟨Finset.univ.filter fun u => t₁.outVertex u ∈ a, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨u, hu, rfl⟩; exact hu
      · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem g₁ hx)
        obtain ⟨u, rfl, -⟩ := h.isAmalgam.inter x y hy.symm
        exact ⟨u, hx, rfl⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨y', hy', e⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem g₁ hu)
        rwa [h.isAmalgam.strictMono₁.injective (e.trans (h.isAmalgam.comm u))] at hy'
      · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_image_of_mem g₂ hy)
        obtain ⟨u, rfl, rfl⟩ := h.isAmalgam.inter x y e
        exact ⟨u, hx, rfl⟩
  · rintro ⟨e, rfl, rfl⟩
    exact h.image_image_eq e

/-- A simplex of the glued triangulation comes from one of the pieces. -/
theorem simplexCases {d : ℕ} (s : t.toTriangulation.Simplex d) :
    (∃ s₁ : t₁.toTriangulation.Simplex d, s₁.1.image g₁ = s.1) ∨
      ∃ s₂ : t₂.toTriangulation.Simplex d, s₂.1.image g₂ = s.1 := by
  rcases h.isAmalgam.exists_mem _ s.2.1 with ⟨a, ha, e⟩ | ⟨a, ha, e⟩
  · exact Or.inl ⟨⟨a, ha, (Finset.card_image_of_injective a
      h.isAmalgam.strictMono₀.injective).symm.trans ((congrArg Finset.card e).trans s.2.2)⟩, e⟩
  · exact Or.inr ⟨⟨a, ha, (Finset.card_image_of_injective a
      h.isAmalgam.strictMono₁.injective).symm.trans ((congrArg Finset.card e).trans s.2.2)⟩, e⟩

/-- A simplex of the first piece in the glued triangulation. -/
def left {d : ℕ} (s : t₁.toTriangulation.Simplex d) : t.toTriangulation.Simplex d :=
  ⟨s.1.image g₁, h.isAmalgam.mem₀ _ s.2.1,
    (Finset.card_image_of_injective _ h.isAmalgam.strictMono₀.injective).trans s.2.2⟩

/-- A simplex of the second piece in the glued triangulation. -/
def right {d : ℕ} (s : t₂.toTriangulation.Simplex d) : t.toTriangulation.Simplex d :=
  ⟨s.1.image g₂, h.isAmalgam.mem₁ _ s.2.1,
    (Finset.card_image_of_injective _ h.isAmalgam.strictMono₁.injective).trans s.2.2⟩

/-- The vertices of a simplex of the first piece keep their order. -/
theorem left_vertex {d : ℕ} (s : t₁.toTriangulation.Simplex d) :
    (h.left s).vertex = g₁ ∘ s.vertex :=
  (Finset.orderEmbOfFin_unique (h.left s).2.2
    (fun a => Finset.mem_image_of_mem g₁ (Finset.orderEmbOfFin_mem _ _ a))
    (h.isAmalgam.strictMono₀.comp s.vertex.strictMono)).symm

/-- The vertices of a simplex of the second piece keep their order. -/
theorem right_vertex {d : ℕ} (s : t₂.toTriangulation.Simplex d) :
    (h.right s).vertex = g₂ ∘ s.vertex :=
  (Finset.orderEmbOfFin_unique (h.right s).2.2
    (fun a => Finset.mem_image_of_mem g₂ (Finset.orderEmbOfFin_mem _ _ a))
    (h.isAmalgam.strictMono₁.comp s.vertex.strictMono)).symm

end IsGluedTriangulation

end FieldTheoryResults.Orbifold

end
