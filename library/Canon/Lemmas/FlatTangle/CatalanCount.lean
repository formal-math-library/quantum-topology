/-
The number of isotopy classes of flat tangles without circles is a Catalan number.
-/
import Canon.Lemmas.FlatTangle.DrawnDiagram
import Canon.Lemmas.TemperleyLieb.Count

/-!
# The number of components of flat tangles without circles

A flat tangle without circles is determined, up to its component in the space of flat tangles, by
the crossingless diagram of the marked points that it joins, and every crossingless diagram occurs.
So there are as many components as crossingless diagrams, a Catalan number.

## Main definitions

* `FlatTangle.Draws T D`: the flat tangle `T` joins the marked points as the diagram `D` says.

## Main results

* `FlatTangle.ncard_eq_catalan`: the number of components.
-/

open Set Topology

namespace FlatTangle

open TemperleyLiebB

variable {m n : ℕ} {T T' : FlatTangle m n} {D D' : Diagram (2 * n) (2 * m)}

/-- The flat tangle `T` joins the marked points as the diagram `D` says. -/
def Draws (T : FlatTangle m n) (D : Diagram (2 * n) (2 * m)) : Prop :=
  ∀ w, boundaryPoint (D.1 w) ∈ connectedComponentIn T.carrier (boundaryPoint w)

/-- Every flat tangle draws a diagram. -/
theorem exists_draws (T : FlatTangle m n) : ∃ D, T.Draws D := by
  obtain ⟨p, hp⟩ := T.isFlatTangle
  obtain ⟨D, hD⟩ := p.exists_diagram
  exact ⟨D, fun w => hp ▸ hD w⟩

/-- The diagram says which marked points are joined. -/
theorem Draws.mem_iff (h : T.Draws D) {w v : Fin (2 * n) ⊕ Fin (2 * m)} (hwv : w ≠ v) :
    boundaryPoint v ∈ connectedComponentIn T.carrier (boundaryPoint w) ↔ D.1 w = v := by
  refine ⟨fun hv => ?_, fun hv => hv ▸ h w⟩
  obtain ⟨p, hp⟩ := T.isFlatTangle
  have hw := h w
  rw [← hp] at hv hw
  exact boundaryPoint_injective (p.eq_of_joined (boundaryPoint_mem w) (boundaryPoint_mem _)
    (boundaryPoint_mem v) (boundaryPoint_injective.ne (D.2.2.1 w).symm)
    (boundaryPoint_injective.ne hwv) hw hv)

/-- A flat tangle draws one diagram only. -/
theorem Draws.unique (h : T.Draws D) (h' : T.Draws D') : D = D' :=
  Subtype.ext (funext fun w => (h.mem_iff (D'.2.2.1 w).symm).1 (h' w))

/-- Every diagram is drawn by a flat tangle without circles. -/
theorem exists_hasNoCircles_draws (D : Diagram (2 * n) (2 * m)) :
    ∃ T : FlatTangle m n, HasNoCircles T.carrier ∧ T.Draws D := by
  obtain ⟨p, hp, h⟩ := exists_embedding_of_diagram D
  exact ⟨⟨p.image, p, rfl⟩, p.sep_image_eq_image_iff.2 hp, h⟩

/-- **Flat tangles without circles lie in one component exactly when they draw one diagram.** -/
theorem Draws.mem_connectedComponent_iff (h : T.Draws D) (h' : T'.Draws D')
    (hT : HasNoCircles T.carrier) (hT' : HasNoCircles T'.carrier) :
    T' ∈ connectedComponent T ↔ D = D' := by
  constructor
  · intro hc
    refine h.unique fun w => ?_
    rw [← mem_connectedComponentIn_iff_of_mem_connectedComponent (boundaryPoint_mem w)
      (boundaryPoint_mem _) (boundaryPoint_injective.ne (D'.2.2.1 w).symm) hc]
    exact h' w
  · rintro rfl
    refine mem_connectedComponent_of_joins hT hT' fun P hP Q hQ hPQ => ?_
    obtain ⟨w, rfl⟩ := exists_boundaryPoint_eq hP
    obtain ⟨v, rfl⟩ := exists_boundaryPoint_eq hQ
    have hwv : w ≠ v := fun h => hPQ (by rw [h])
    rw [h.mem_iff hwv, h'.mem_iff hwv]

/-- **The number of components of flat tangles without circles** is a Catalan number: so many flat
tangles are in a set that has one point in each of these components. -/
theorem ncard_eq_catalan {S : Set (FlatTangle m n)} (hS : ∀ T ∈ S, HasNoCircles T.carrier)
    (h : ∀ T : FlatTangle m n, HasNoCircles T.carrier → ∃! P, P ∈ S ∧ P ∈ connectedComponent T) :
    S.ncard = catalan (m + n) := by
  choose T hT hTD using exists_hasNoCircles_draws (m := m) (n := n)
  choose P hP using fun D => (h (T D) (hT D)).exists
  have hrange : range P = S := by
    refine Subset.antisymm ?_ fun b hb => ?_
    · rintro _ ⟨D, rfl⟩
      exact (hP D).1
    · obtain ⟨D, hD⟩ := b.exists_draws
      exact ⟨D, (h (T D) (hT D)).unique (hP D)
        ⟨hb, ((hTD D).mem_connectedComponent_iff hD (hT D) (hS b hb)).2 rfl⟩⟩
  have hinj : Function.Injective P := fun D D' hDD' => by
    have h₁ := (hP D).2
    rw [hDD'] at h₁
    exact ((hTD D).mem_connectedComponent_iff (hTD D') (hT D) (hT D')).1 <| by
      rw [connectedComponent_eq h₁, ← connectedComponent_eq (hP D').2]
      exact mem_connectedComponent
  rw [← hrange, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
    card_diagram, if_pos ⟨n + m, by ring⟩]
  congr 1
  omega

end FlatTangle
