import Canon.Lemmas.AlgebraicTopology.KanRealization.Product

/-!
# Points of two realisations in simplices of the same dimension

A point of the realisation of `X` and a point of the realisation of `Y` have the same coordinates in
suitable simplices of the same dimension. A family of maps on all simplices that is compatible with
faces and degeneracies is a map out of the realisation.

## Main results

* `ComplementaryLemmas.exists_common_coordinates`
* `ComplementaryLemmas.exists_map_simplexMap`
-/

universe u v

open CategoryTheory Simplicial SSet

namespace ComplementaryLemmas

variable {X Y : SSet.{u}}

/-- Two points have the same interior coordinates in suitable simplices. -/
theorem exists_common_coordinates (x : SSet.toTop.obj X) (y : SSet.toTop.obj Y) :
    ∃ (k : ℕ) (σ : X _⦋k⦌) (τ : Y _⦋k⦌) (w : _root_.stdSimplex ℝ (Fin (k + 1))),
      (∀ j, 0 < w j) ∧ simplexMap σ w = x ∧ simplexMap τ w = y := by
  obtain ⟨p, σ, t, rfl⟩ := exists_simplexMap_eq x
  obtain ⟨q, τ, s, rfl⟩ := exists_simplexMap_eq y
  obtain ⟨k, c, w, rfl, rfl⟩ := exists_chain t s
  obtain ⟨l, i, w, -, hw, rfl⟩ := exists_interior_face w
  let a : ⦋k⦌ ⟶ ⦋p⦌ := SimplexCategory.mkHom (OrderHom.fst.comp c)
  let b : ⦋k⦌ ⟶ ⦋q⦌ := SimplexCategory.mkHom (OrderHom.snd.comp c)
  refine ⟨l, X.map i.op (X.map a.op σ), Y.map i.op (Y.map b.op τ), w, hw, ?_, ?_⟩
  · rw [simplexMap_map, simplexMap_map]
    rfl
  · rw [simplexMap_map, simplexMap_map]
    rfl

/-- A compatible family of maps on the simplices is a map out of the realisation. -/
theorem exists_map_simplexMap {Z : Type v} [TopologicalSpace Z]
    (F : ∀ n, X _⦋n⦌ → C(_root_.stdSimplex ℝ (Fin (n + 1)), Z))
    (hF : ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : X _⦋n⦌) (t),
      F m (X.map f.op σ) t = F n σ (_root_.stdSimplex.map f t)) :
    ∃ G : C(SSet.toTop.obj X, Z), ∀ n (σ : X _⦋n⦌) t, G (simplexMap σ t) = F n σ t := by
  obtain ⟨G, hG, -⟩ := existsUnique_desc (X := X) (fun n σ => F n σ.1) fun n m k σ f e τ h t => by
    rw [← hF, ← hF, h]
  refine ⟨G, fun n σ t => ?_⟩
  obtain ⟨m, e, -, y, rfl⟩ := X.exists_nonDegenerate σ
  rw [simplexMap_map, hF, hG]

end ComplementaryLemmas
