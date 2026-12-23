import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Faces.Types
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.Basic
import Mathlib.Algebra.Ring.Periodic

/-!
# The graph on the dual sphere does not represent all periodic types

Let the vertices of a labelled graph stand for the points of the dual knot on its sphere, with
their signs up to a common one, its positions run periodically over the gaps of the knot, and its
regions stand for faces of the trace. If the components off the sphere in the source are simply
connected, then some periodic type is uniform on no region.

## Main results

* `Canon.SpherePair.Gluing.GoodLevels.exists_periodic_type_not_uniform`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair.Gluing.GoodLevels

variable {S : Gluing} (L : S.GoodLevels) {V : Type*} [Fintype V] {m : ℕ} [NeZero m]
  {Γ : LabelledGraph V m} {kept : Finset (GraphDart V m)} {G : Type*} [Fintype G]

/-- **The graph does not represent all periodic types.** If each disc region has at least two
corners and they are joined in its face off the level of the knot, then some type with the period
of the gaps is uniform on no region. -/
theorem exists_periodic_type_not_uniform (hsc : L.level.HasSimplyConnectedSides) (R : Γ.Regions
    kept G)
    (vertex : V ≃ L.dualLevel.points)
    (hsign : ∀ v w, Γ.sign v = Γ.sign w ↔ L.dualLevel.crossingSign (vertex v : Circle) =
      L.dualLevel.crossingSign (vertex w : Circle))
    {J : Type*} [Fintype J] (a b : J → ℝ) (hab : ∀ i, a i < b i ∧ b i ≤ a i + 2 * π)
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hfree : ∀ i, ∀ s ∈ Ioo (a i) (b i), Circle.exp s ∉ L.level.points)
    (hgaps : ∀ u, u ∉ L.level.points → ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    (gap : ZMod m → J) {shift : ZMod m} (hgap : Function.Periodic gap shift)
    (ang : GraphDart V m → ℝ → ℝ)
    (hang : ∀ d, ContinuousOn (ang d) (Ioo (a (gap d.2)) (b (gap d.2))))
    (hroot : ∀ d, ∀ s ∈ Ioo (a (gap d.2)) (b (gap d.2)),
      Circle.exp (ang d s) ^ S.framing * (vertex d.1 : Circle) = Circle.exp s)
    (hroots : ∀ i v θ, Circle.exp θ ^ S.framing * (vertex v : Circle) =
        Circle.exp ((a i + b i) / 2) →
      ∃ d : GraphDart V m,
        gap d.2 = i ∧ Circle.exp (ang d ((a i + b i) / 2)) = Circle.exp θ)
    (hinj : ∀ d d' : GraphDart V m, gap d.2 = gap d'.2 →
      Circle.exp (ang d ((a (gap d.2) + b (gap d.2)) / 2)) =
        Circle.exp (ang d' ((a (gap d'.2) + b (gap d'.2)) / 2)) → d = d')
    (Face : G → Set S.source.carrier)
    (hsub : ∀ x, Face x ⊆ (coreCircle S.tube)ᶜ ∩ {p | L.dualLevel.side (S.map p) = 0})
    (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle S.tube))
    (hcover : (coreCircle S.tube)ᶜ ∩ {p | L.dualLevel.side (S.map p) = 0} ⊆ ⋃ x, Face x)
    (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ {p | L.level.side p = 0})
    (hstrip : ∀ d, ∀ s ∈ Ioo (a (gap d.2)) (b (gap d.2)), ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (Circle.exp s, (r : ℂ) * Circle.exp (ang d s)) ∈ Face (R.region d))
    (hjoin : ∀ x, R.euler x = 1 → ∃ A, IsPreconnected A ∧ A ⊆ Face x \ {p | L.level.side p = 0} ∧
      ∀ d, R.region d = x → ∃ s ∈ Ioo (a (gap d.2)) (b (gap d.2)), ∃ r ∈ Ioo (0 : ℝ) 1,
        S.tube (Circle.exp s, (r : ℂ) * Circle.exp (ang d s)) ∈ A)
    (htwo : ∀ x, R.euler x = 1 → ∃ d d', d ≠ d' ∧ R.region d = x ∧ R.region d' = x) :
    ∃ τ : ZMod m → Bool, Function.Periodic τ shift ∧ ∀ x, ¬ R.Uniform τ x := by
  classical
  have key := L.not_forall_uniform_face hsc a b hab hdisj hfree hgaps Face hsub hclosed hcover hmeet
    (fun d => (vertex d.1 : Circle)) (fun d => (vertex d.1).2) (fun d => gap d.2) ang hang hroot
    (fun i v hv θ hθ => hroots i (vertex.symm ⟨v, hv⟩) θ (by simpa using hθ))
    hinj R.region hstrip {x | R.euler x = 1} hjoin fun x hx => by
      obtain ⟨d, d', hne, h, h'⟩ := htwo x hx
      exact Finset.one_lt_card.2 ⟨d, by simp [h], d', by simp [h'], hne⟩
  simp only [not_forall, not_exists, not_and] at key
  obtain ⟨τ, hτ⟩ := key
  refine ⟨fun i => decide (τ (gap i) = 1), fun i => by simp only [hgap i], fun x hx => ?_⟩
  obtain ⟨d, d', hd, hd', hne⟩ := hτ x hx.1
  refine hne ?_
  have hval := hx.2 d d' hd hd'
  have hs := hsign d.1 d'.1
  simp only [LabelledGraph.value] at hval
  rcases Int.units_eq_one_or (L.dualLevel.crossingSign (vertex d.1 : Circle)) with e | e <;>
    rcases Int.units_eq_one_or (L.dualLevel.crossingSign (vertex d'.1 : Circle)) with e' | e' <;>
    rcases Int.units_eq_one_or (τ (gap d.2)) with f | f <;>
    rcases Int.units_eq_one_or (τ (gap d'.2)) with f' | f' <;>
    cases hv : Γ.sign d.1 <;> cases hw : Γ.sign d'.1 <;>
    simp [e, e', f, f', hv, hw] at hs hval ⊢

end Canon.SpherePair.Gluing.GoodLevels
