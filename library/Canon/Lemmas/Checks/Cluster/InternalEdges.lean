/-
The inner vertices of a 2-triangulation are the internal edges.
-/
import Canon.Cluster.MTriangulationQuiver

/-!
# The inner vertices of a 2-triangulation

For `m = 2` the vertices of the `m`-triangulation of a triangulated surface that carry a cluster
coordinate are the middle points of the internal edges.

## Main results

* `Checks.exists_equiv_innerVertex_two`: the bijection with the internal edges.
-/

namespace Checks

open Cluster

variable {F E : Type*}

/-- The side on which a vertex of the 2-triangulation of a triangle lies. -/
def midpointSide (p : TriangleVertex 2) : Fin 3 :=
  if p.y = 0 then 0 else if p.x = 0 then 1 else 2

/-- The vertices of the 2-triangulation of a triangle are the three middle points of its sides: one
weight is `0` and the other two are `1`. -/
theorem triangleVertex_two_cases (p : TriangleVertex 2) :
    p.x = 0 ∧ p.y = 1 ∧ p.z = 1 ∨ p.x = 1 ∧ p.y = 0 ∧ p.z = 1 ∨ p.x = 1 ∧ p.y = 1 ∧ p.z = 0 := by
  have := p.valid
  omega

/-- The corner `k + 2` of the triangle has weight `0` exactly at the vertex on the side `k`. -/
theorem faceWeight_eq_zero_iff (p : TriangleVertex 2) (k : Fin 3) :
    faceWeight p (k + 2) = 0 ↔ midpointSide p = k := by
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := triangleVertex_two_cases p <;>
    fin_cases k <;> simp [faceWeight, midpointSide, h1, h2, h3]

/-- The two corners of the side on which a vertex lies have weight `1` there. -/
theorem faceWeight_midpointSide (p : TriangleVertex 2) :
    faceWeight p (midpointSide p) = 1 ∧ faceWeight p (midpointSide p + 1) = 1 := by
  obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := triangleVertex_two_cases p <;>
    simp [faceWeight, midpointSide, h1, h2, h3]

/-- Each side of the triangle carries exactly one vertex of the 2-triangulation. -/
theorem bijective_midpointSide : Function.Bijective midpointSide := by
  refine ⟨fun p q h => ?_, fun k => ?_⟩
  · obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := triangleVertex_two_cases p <;>
      obtain ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ := triangleVertex_two_cases q <;>
        simp [midpointSide, h1, h2, h4, h5] at h <;> ext <;> omega
  · fin_cases k
    · exact ⟨⟨1, 0, 1, by simp⟩, by simp [midpointSide]⟩
    · exact ⟨⟨0, 1, 1, by simp⟩, by simp [midpointSide]⟩
    · exact ⟨⟨1, 1, 0, by simp⟩, by simp [midpointSide]⟩

/-- The middle points of two sides are glued exactly when the two sides are glued. -/
theorem vertexGlued_two_iff (side : F → Fin 3 → E) (a b : F × TriangleVertex 2) :
    VertexGlued side 2 a b ↔ a ≠ b ∧
      side a.1 (midpointSide a.2) = side b.1 (midpointSide b.2) := by
  constructor
  · rintro ⟨k, l, h1, h2, h3, h4, -⟩
    rw [faceWeight_eq_zero_iff] at h3 h4
    subst h3 h4
    exact ⟨fun h => h1 (by rw [h]), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨_, _, fun h => h1 ?_, h2, (faceWeight_eq_zero_iff _ _).2 rfl,
      (faceWeight_eq_zero_iff _ _).2 rfl, ?_, ?_⟩
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
      exact Prod.ext h3 (bijective_midpointSide.1 h4)
    · rw [(faceWeight_midpointSide _).1, (faceWeight_midpointSide _).2]
    · rw [(faceWeight_midpointSide _).1, (faceWeight_midpointSide _).2]

/-- **For `m = 2` the vertices with a coordinate are the internal edges**: a vertex corresponds to
the edge on which it lies. -/
theorem exists_equiv_innerVertex_two (side : F → Fin 3 → E) :
    ∃ e : InnerVertex side 2 ≃
        {i : E // ∃ p q : F × Fin 3, p ≠ q ∧ side p.1 p.2 = i ∧ side q.1 q.2 = i},
      ∀ (v : InnerVertex side 2) (a : F × TriangleVertex 2) (k : Fin 3), Quot.mk _ a = v.1 →
        faceWeight a.2 (k + 2) = 0 → (e v : E) = side a.1 k := by
  let f : Quot (VertexGlued side 2) → E :=
    Quot.lift (fun a => side a.1 (midpointSide a.2)) fun a b h => ((vertexGlued_two_iff ..).1 h).2
  have hf : ∀ v : InnerVertex side 2,
      ∃ p q : F × Fin 3, p ≠ q ∧ side p.1 p.2 = f v.1 ∧ side q.1 q.2 = f v.1 := by
    rintro ⟨⟨a⟩, ha⟩
    obtain ⟨q, hq, h⟩ := ha a rfl _ ((faceWeight_eq_zero_iff _ _).2 rfl)
    exact ⟨_, q, hq.symm, rfl, h⟩
  refine ⟨Equiv.ofBijective (fun v => ⟨f v.1, hf v⟩) ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩ h
    refine Subtype.ext ?_
    by_cases hab : a = b
    · exact congrArg (Quot.mk _) hab
    · exact Quot.sound ((vertexGlued_two_iff ..).2 ⟨hab, congrArg Subtype.val h⟩)
  · rintro ⟨i, ⟨F₁, k⟩, q, hpq, h1, h2⟩
    obtain ⟨p, rfl⟩ := bijective_midpointSide.2 k
    refine ⟨⟨Quot.mk _ (F₁, p), ?_⟩, Subtype.ext h1⟩
    rintro a ha k hk
    rw [faceWeight_eq_zero_iff] at hk
    subst hk
    have h3 : side a.1 (midpointSide a.2) = i := (congrArg f ha).trans h1
    by_cases h4 : (F₁, midpointSide p) = (a.1, midpointSide a.2)
    · exact ⟨q, fun h => hpq (h4.trans h.symm), h2.trans h3.symm⟩
    · exact ⟨_, h4, h1.trans h3.symm⟩
  · rintro ⟨_, hv⟩ a k rfl hk
    rw [faceWeight_eq_zero_iff] at hk
    subst hk
    rfl

end Checks
