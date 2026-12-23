import Canon.Topology.PiecewiseLinear.Spine
import Canon.Lemmas.Topology.TetrahedralGluing.MoveEquivalence

/-!
# Dual spines along moves of gluings

A class of gluings closed under the moves, each with dual spines of the manifold, on which a
2–3 move exchanges the dual spines by a move of spines, turns moves of gluings into a sequence of
2–3 and 3–2 moves of special spines.

* `Canon.GluingSpines.exists_spineMoves_of_moveEquivalent`: the sequence of spines.
-/

open Geometry Geometry.SimplicialComplex

namespace Canon.GluingSpines

/-- Moves of gluings are followed by moves of their dual spines. -/
theorem exists_spineMoves_of_moveEquivalent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : SimplicialComplex ℝ E} (Good : ∀ {σ : Type}, TetrahedralGluing σ → Prop)
    (Dual : ∀ {σ : Type}, TetrahedralGluing σ →
      (Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ)) → Prop)
    (hmove : ∀ {σ τ : Type} [Finite σ] [Finite τ] {A : TetrahedralGluing σ}
      {B : TetrahedralGluing τ}, A.IsTwoThreeMove B → (Good A ↔ Good B))
    (hgood : ∀ {σ τ : Type} {A : TetrahedralGluing σ} {B : TetrahedralGluing τ},
      A.IsIso B → Good A → Good B)
    (hdual : ∀ {σ τ : Type} {A : TetrahedralGluing σ} {B : TetrahedralGluing τ} {X},
      A.IsIso B → Dual A X → Dual B X)
    (hexists : ∀ {σ : Type} [Finite σ] {A : TetrahedralGluing σ}, Good A →
      ∃ X, Dual A X ∧ IsSpecialSpine M X.2)
    (hspine : ∀ {σ τ : Type} [Finite σ] [Finite τ] {A : TetrahedralGluing σ}
      {B : TetrahedralGluing τ} {X Y}, A.IsTwoThreeMove B → Good A → Dual A X → Dual B Y →
        IsSpineMoveTwoThree X.2 Y.2 ∧ IsSpineMoveThreeTwo Y.2 X.2)
    {σ σ' : Type} [Finite σ] {g : TetrahedralGluing σ} {g' : TetrahedralGluing σ'}
    (h : g.MoveEquivalent g') (hg : Good g) {X : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ)}
    (hX : Dual g X) :
    Good g' ∧ ∃ R, Relation.ReflTransGen
      (fun X Y : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ) =>
        IsSpecialSpine M Y.2 ∧ (IsSpineMoveTwoThree X.2 Y.2 ∨ IsSpineMoveThreeTwo X.2 Y.2))
      X R ∧ Dual g' R := by
  suffices hY : ∀ Y : Σ σ : Type, TetrahedralGluing σ,
      Relation.ReflTransGen TetrahedralGluing.MoveStep ⟨σ, g⟩ Y → Good Y.2 ∧
      ∃ R, Relation.ReflTransGen
        (fun X Y : Σ m : ℕ, SimplicialComplex ℝ (Fin m → ℝ) =>
          IsSpecialSpine M Y.2 ∧ (IsSpineMoveTwoThree X.2 Y.2 ∨ IsSpineMoveThreeTwo X.2 Y.2))
        X R ∧ Dual Y.2 R from hY ⟨σ', g'⟩ h
  intro Y hY
  induction hY with
  | refl => exact ⟨hg, X, .refl, hX⟩
  | @tail A B hA hstep ih =>
    obtain ⟨hgA, R, hR, hRA⟩ := ih
    have : Finite A.1 := TetrahedralGluing.MoveEquivalent.finite (K := g) (L := A.2) hA
    have : Finite B.1 :=
      TetrahedralGluing.MoveEquivalent.finite (K := g) (L := B.2) (hA.tail hstep)
    rcases hstep with hs | hs | hs
    · have hgB := (hmove hs).1 hgA
      obtain ⟨S, hS, hSs⟩ := hexists hgB
      exact ⟨hgB, S, hR.tail ⟨hSs, .inl (hspine hs hgA hRA hS).1⟩, hS⟩
    · have hgB := (hmove hs).2 hgA
      obtain ⟨S, hS, hSs⟩ := hexists hgB
      exact ⟨hgB, S, hR.tail ⟨hSs, .inr (hspine hs hgB hS hRA).2⟩, hS⟩
    · exact ⟨hgood hs hgA, R, hR, hdual hs hRA⟩

end Canon.GluingSpines
