/-
The squares of an ideal triangulation and their lifts to the universal cover.
-/
import Canon.Lemmas.Checks.BonahonLiu.Squares
import Canon.Lemmas.FareySet.FaceCusps

/-!
# The squares of an ideal triangulation and their lifts

A component of an ideal triangulation that separates two different faces is the diagonal of the
square which these faces form.  `FareySet.IdealTriangulation.IsQuadrilateral` names the squares by
the four cusps of the universal cover that are the corners of a lift; here the lift itself is
given.

## Main statement

* `Checks.BonahonLiu.isQuadrilateral_iff_exists_lift`: four cusps span a square exactly when they
  are the corners of a lift of two different faces glued along a common side.
-/

open Filter Set Topology

namespace Checks.BonahonLiu

open _root_.FareySet _root_.FareySet.IdealTriangulation Surface

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {ι : Type*}

/-- **The squares are the pairs of different faces with a common side.**  Every triangulation `T`
of the Farey set comes from an ideal triangulation `T₀` of the surface: a pair of cusps has the
index `i` exactly when a lift of the component `i` of `T₀` joins them.  The cusps `v₁`, `v₂`, `v₃`,
`v₄` span a square of `T` with the diagonal `v₂v₄` exactly when two different faces `f` and `f'` of
`T₀` with a common side have lifts `J` and `J'` to the universal cover that agree along this side,
the vertices of the first being `v₂`, `v₄`, `v₁` and those of the second `v₄`, `v₂`, `v₃`. -/
theorem isQuadrilateral_iff_exists_lift (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι),
      (∀ s i, T.label s = some i ↔ ∃ (w : Ioo (0 : ℝ) 1 → E) (a b : C), s = s(a, b) ∧
        Continuous w ∧ Function.Injective (p ∘ w) ∧ range (p ∘ w) = T₀.edgeSet i ∧
        Tendsto w (comap Subtype.val (𝓝 0)) (cusp a) ∧
        Tendsto w (comap Subtype.val (𝓝 1)) (cusp b)) ∧
      ∀ v₁ v₂ v₃ v₄, T.IsQuadrilateral v₁ v₂ v₃ v₄ ↔
        ∃ (f f' : Fin n) (k k' : Fin 3) (J J' : idealTriangle → E),
          f ≠ f' ∧ T₀.side f k = T₀.side f' k' ∧ Continuous J ∧ Continuous J' ∧
          (∀ y, p (J y) = T₀.faceMap f y) ∧ (∀ y, p (J' y) = T₀.faceMap f' y) ∧
          (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
            T₀.faceMap f y = T₀.faceMap f' y' → J y = J' y') ∧
          (∀ j, Tendsto J (vertexFilter (k + j)) (cusp (![v₂, v₄, v₁] j))) ∧
          ∀ j, Tendsto J' (vertexFilter (k' + j)) (cusp (![v₄, v₂, v₃] j)) := by
  obtain ⟨n, T₀, h⟩ := exists_records T
  obtain ⟨π, hπ, hL⟩ := id h
  refine ⟨n, T₀, Checks.FareySet.label_eq_some_iff_exists_lift
    ⟨n, T₀, π, hπ, hL, fun _ => rfl⟩, fun v₁ v₂ v₃ v₄ => ?_⟩
  let P : C(E, S) := ⟨p, T.isQuotientCoveringMap.continuous⟩
  let T' : FareySet.IdealTriangulation G P cusp ι := T
  constructor
  · intro hQ
    obtain ⟨hA, hB⟩ := isCorner_of_isLiftedSquare (T := T') hQ.1
    obtain ⟨f, f', k, k', J, J', hne, hl, hs, hJ, hJ', hag, hv, hv'⟩ :=
      exists_adjacent_isFaceLift (T := T') hπ hL hA hB
    obtain ⟨f₁, f₂, hf, h₁, h₂⟩ := (isQuadrilateral_iff_of_records h hQ.1 hl).1 hQ
    obtain ⟨k₁, e₁⟩ := exists_side_eq h₁
    obtain ⟨k₂, e₂⟩ := exists_side_eq h₂
    have hmem : ∀ q : Fin n × Fin 3, T₀.side q.1 q.2 = T₀.side f k → q.1 = f ∨ q.1 = f' := by
      intro q hq
      rcases T₀.side_le_two (f, k) (f', k') q hs (hs.symm.trans hq.symm) with e | e | e
      exacts [absurd e hne, .inr (congrArg Prod.fst e.symm), .inl (congrArg Prod.fst e.symm)]
    refine ⟨f, f', k, k', J, J', fun e => hf ?_, hs, hJ.1, hJ'.1, hJ.2, hJ'.2, hag, hv, hv'⟩
    have a₁ := hmem (f₁, k₁) e₁
    have a₂ := hmem (f₂, k₂) e₂
    rw [← e, or_self] at a₁ a₂
    exact a₁.trans a₂.symm
  · rintro ⟨f, f', k, k', J, J', hf, hs, hJc, hJc', hJ, hJ', -, hv, hv'⟩
    obtain ⟨v, hc, w⟩ := exists_isLiftedFace_of_isFaceLift (T := T') hπ hL ⟨hJc, hJ⟩
    obtain ⟨v', hc', w'⟩ := exists_isLiftedFace_of_isFaceLift (T := T') hπ hL ⟨hJc', hJ'⟩
    have e := fun j => T'.eq_of_tendsto_vertexFilter (w (k + j)) (hv j)
    have e' := fun j => T'.eq_of_tendsto_vertexFilter (w' (k' + j)) (hv' j)
    have e₀ : v k = v₂ := (congrArg v (add_zero k)).symm.trans (e 0)
    have e₀' : v' k' = v₄ := (congrArg v' (add_zero k')).symm.trans (e' 0)
    have hq := isLiftedSquare_of_adjacent (hc k).1 (hc' k').1 (e₀'.trans (e 1).symm)
      ((e' 1).trans e₀.symm)
    have hl := hπ.label_eq _ _ _ (hc k).1
    rw [(hc k).2, e₀, e 1] at hl
    rw [e₀, e 1, e 2, e' 2] at hq
    have hsub : ∀ f k, T₀.edgeSet (T₀.side f k) ⊆ T₀.faceSet f := by
      intro f k s hs
      rw [← range_edgeArc] at hs
      obtain ⟨t, rfl⟩ := hs
      exact ⟨_, rfl⟩
    exact (isQuadrilateral_iff_of_records h hq hl).2 ⟨f, f', hf, hsub f k, hs ▸ hsub f' k'⟩

end Checks.BonahonLiu
