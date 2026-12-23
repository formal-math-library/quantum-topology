/-
The faces in the bulk of Feynman graphs as sums of terms in Stokes' formula.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace

/-!
# The faces in the bulk of Feynman graphs in Stokes' formula

The integrals over the faces in the bulk of the Feynman graphs with a given number of edges are, up
to a common sign, the terms of these faces in Stokes' formula for the pairings of the field
insertions.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.sum_bulkFaces`: **the faces of the graphs with given numbers of
  vertices and edges.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P) {ι : Type}
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}

/-- The contribution of faces of a graph in terms of Stokes' formula. -/
theorem bulkFaces_eq (Γ : FeynmanGraph V k (boundaryWord l)) {p : ℕ → Prop} [DecidablePred p]
    (hp : ∀ c, p c → 2 ≤ c) : W.bulkFaces Γ p =
      ((((configurationDimension n k (boundaryVertices l).length : ℤ) +
        (W.fields ι).listDegree l).negOnePow : ℤˣ) : ℤ) * ∑ δ : Γ.Decoration,
          ∑ T : InteriorStratum k with p T.1.card,
            graphFaceValue (V := V.toInteraction) (G := W.gaugeData) δ.next (Sum.inr T) := by
  simp only [bulkFaces, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => (Finset.sum_bij (fun T _ => T.1) (fun T hT => ?_)
    (fun T _ T' _ h => Subtype.ext h) (fun s hs => ?_) fun T _ => ?_).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hT).2⟩
  · have hs' := (Finset.mem_filter.1 hs).2
    exact ⟨⟨s, hp _ hs'⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩, rfl⟩
  · exact (W.faceIntegral_graphForm δ T.2).symm

open Classical in
/-- Sums over decorated graphs are sums over pairings of the field insertions. -/
theorem sum_decorations {R : Type*} [AddCommMonoid R]
    (F : ∀ τ : Fin k → V.Monomial, (_root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l →
      _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l ⊕ Fin l.length) → R) :
    ∑ Γ : FeynmanGraph V k (boundaryWord l), ∑ δ : Γ.Decoration, F Γ.monomial δ.next =
      ∑ τ : Fin k → V.Monomial, ∑ Γ with IsGraph V.toInteraction W.gaugeData τ l Γ, F τ Γ := by
  refine (Finset.sum_sigma' _ _ _).trans (Eq.trans ?_ (Finset.sum_sigma' _ _ _).symm)
  refine Finset.sum_bij (fun x _ => ⟨x.1.monomial, x.2.next⟩) (fun x _ => ?_)
    (fun x _ y _ h => eq_of_next_eq h) (fun x hx => ?_) fun x _ => rfl
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, W.isGraph_next x.2⟩⟩
  · obtain ⟨Γ, δ, h⟩ := W.exists_next_eq (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).2
    exact ⟨⟨Γ, δ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩

open Classical in
/-- **The faces in the bulk of the graphs with a given number of edges** are the faces in Stokes'
formula, up to a sign. -/
theorem sum_bulkFaces {p : ℕ → Prop} [DecidablePred p] (hp : ∀ c, p c → 2 ≤ c) (e : ℕ) :
    ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ.edges.length = e, W.bulkFaces Γ p =
      ((((configurationDimension n k (boundaryVertices l).length : ℤ) +
        (W.fields ι).listDegree l).negOnePow : ℤˣ) : ℤ) *
          ∑ τ : Fin k → V.Monomial, ∑ Γ with IsGraph V.toInteraction W.gaugeData τ l Γ ∧
            edgeCount V.toInteraction W.gaugeData τ l Γ = e,
              ∑ T : InteriorStratum k with p T.1.card, graphFaceValue Γ (Sum.inr T) := by
  simp only [W.bulkFaces_eq _ hp, ← Finset.mul_sum]
  refine congrArg _ (Eq.trans ?_ ((W.sum_decorations fun τ Γ =>
    if edgeCount V.toInteraction W.gaugeData τ l Γ = e then
      ∑ T : InteriorStratum k with p T.1.card, graphFaceValue Γ (Sum.inr T) else 0).trans ?_))
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Γ _ => ?_
    simp only [W.edgeCount_next]
    split_ifs with h
    exacts [rfl, Finset.sum_const_zero.symm]
  · exact Finset.sum_congr rfl fun τ _ => by rw [← Finset.sum_filter, Finset.filter_filter]

open Classical in
/-- The faces in Stokes' formula cancel if those of the graphs with each diagram do. -/
theorem sum_graphFaceValue_eq_zero {p : ℕ → Prop} [DecidablePred p] (hp : ∀ c, p c → 2 ≤ c) {e : ℕ}
    (h : ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ.edges.length = e, W.bulkFaces Γ p = 0) :
    ∑ τ : Fin k → V.Monomial, ∑ Γ with IsGraph V.toInteraction W.gaugeData τ l Γ ∧
      edgeCount V.toInteraction W.gaugeData τ l Γ = e,
        ∑ T : InteriorStratum k with p T.1.card, graphFaceValue Γ (Sum.inr T) = 0 := by
  rw [W.sum_bulkFaces hp] at h
  exact (mul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 (Units.ne_zero _))

end FieldTheoryResults.BVBFV.ResidualSpace
