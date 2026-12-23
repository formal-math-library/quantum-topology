/-
The coloured systems of tetrahedra of a special orbifold datum.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.CollarSigns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.OfTriangulation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Combinatorics
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerLabel

/-!
# The systems of tetrahedra of the state sum

The graph dual to an ordered triangulation is the dual graph of the system of its tetrahedra with
the vertices in the reversed order: every face has the colour `T` and a tetrahedron has `α` or
`ᾱ` with the powers of `ψ` that its edges receive.  Reversing four vertices is an even
permutation, so it keeps the signs.  The powers are any exponents that add up at every edge to
`2` inside and to `1` on the boundary.

## Main definitions

* `FieldTheoryResults.Orbifold.constData X f`: colours on a system with one colour of faces.
* `FieldTheoryResults.Orbifold.datumData D T w`: the colours of `D` with the exponents `w`.
* `FieldTheoryResults.Orbifold.IsWeighting T w`: the exponents add up to the weights of the edges.
* `FieldTheoryResults.Orbifold.reversed T`, `FieldTheoryResults.Orbifold.reversedSign`: the reversed order.

## Main results

* `FieldTheoryResults.Orbifold.isFundamentalCycle_reversedSign`: the signs are kept.
* `FieldTheoryResults.Orbifold.datumCoupon_reversedExponent`: the coupons are those of the dual graph.
-/

open Function Finset AbstractSimplicialComplex
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DefectTQFT TensorCat
open Canon.Stellar (push)

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-! ### The colours -/

section Colours

variable {W : Type} [TopologicalSpace W] {B : Set W} {C : Type u} [Category.{v} C]
  [MonoidalCategory C]

/-- Colours on a system with the one colour `X` of faces and the coupons `f`. -/
def constData {T : TetraSystem W B} (X : C) (f : Fin T.card → (X ⊗ X ⟶ X ⊗ X)) : T.DualData C :=
  ⟨fun _ => X, fun _ _ _ => rfl, f⟩

/-- Exponents at the edges of a tetrahedron, read in the reversed order of its vertices. -/
def reversedExponent (m : Fin 4 → Fin 4 → ℕ) (i j : Fin 4) : ℕ :=
  m j.rev i.rev

/-- Reading twice in the reversed order changes nothing. -/
theorem reversedExponent_reversedExponent (m : Fin 4 → Fin 4 → ℕ) :
    reversedExponent (reversedExponent m) = m := by
  funext i j
  simp [reversedExponent]

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ)

/-- The coupon of a tetrahedron of a system: `ᾱ` when it is positive and `α` otherwise, with the
exponents `m` at its edges. -/
def datumCoupon (p : Bool) (m : Fin 4 → Fin 4 → ℕ) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  couponLabel D (if p then -1 else 1) (reversedExponent m)

/-- The colours of the datum with the exponents `w`. -/
def datumData (T : TetraSystem W B) (w : Fin T.card → Fin 4 → Fin 4 → ℕ) : T.DualData C :=
  constData D.T fun t => datumCoupon D (T.positive t) (w t)

/-- A coupon reads the exponents at increasing pairs only. -/
theorem datumCoupon_congr (p : Bool) {m m' : Fin 4 → Fin 4 → ℕ}
    (h : ∀ x y, x < y → m x y = m' x y) : datumCoupon D p m = datumCoupon D p m' := by
  simp only [datumCoupon, couponLabel, lowRow, highRow, reversedExponent]
  rw [h _ _ (by decide), h _ _ (by decide), h _ _ (by decide), h _ _ (by decide),
    h _ _ (by decide), h _ _ (by decide)]

/-- **In the reversed order the coupons are those of the dual graph.** -/
theorem datumCoupon_reversedExponent (ε : ℤˣ) (n : Fin 4 → Fin 4 → ℕ) :
    datumCoupon D (ε == -1) (reversedExponent n) = couponLabel D ε n := by
  rw [datumCoupon, reversedExponent_reversedExponent]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

end Colours

/-! ### The reversed order -/

section Reversed

variable {W : Type} [TopologicalSpace W] {T : TriangulationB W} {d : ℕ}

variable (T) in
/-- A triangulation with the order of its vertices reversed. -/
def reversed : TriangulationB W :=
  T.reindex Fin.revPerm

/-- A simplex in the reversed order. -/
def reversedSimplex : T.Simplex d ≃ (reversed T).Simplex d :=
  (TriangulationB.reindexSimplexEquiv Fin.revPerm d).symm

/-- The vertices of a simplex in the reversed order. -/
theorem reversedSimplex_vertex (s : T.Simplex d) (i : Fin (d + 1)) :
    (reversedSimplex s).vertex i = (s.vertex i.rev).rev := by
  have h := Finset.orderEmbOfFin_unique (s := (reversedSimplex s).1) (h := (reversedSimplex s).2.2)
    (f := fun i => (s.vertex i.rev).rev)
    (fun i => Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem s.1 s.2.2 i.rev))
    fun i j hij => Fin.rev_lt_rev.2 (s.vertex.strictMono (Fin.rev_lt_rev.2 hij))
  exact (congrFun h i).symm

/-- A simplex in the reversed order is the same map, read backwards. -/
theorem reversedSimplex_toSingular (s : T.Simplex d) (y : stdSimplex ℝ (Fin (d + 1))) :
    (reversedSimplex s).toSingular y = s.toSingular (stdSimplex.map Fin.rev y) := by
  refine congrArg T.toHomeomorph (Subtype.ext (funext fun v => ?_))
  have e : (stdSimplex.map (reversedSimplex s).vertex y : stdSimplex ℝ (Fin T.numVertices)) =
      stdSimplex.map Fin.rev (stdSimplex.map s.vertex (stdSimplex.map Fin.rev y)) := by
    simp only [stdSimplex.map_comp_apply]
    exact congrArg (fun f => stdSimplex.map f y) (funext (reversedSimplex_vertex s))
  show (stdSimplex.map (reversedSimplex s).vertex y : Fin T.numVertices → ℝ) v.rev = _
  refine (congrArg (fun z : stdSimplex ℝ (Fin T.numVertices) =>
    (z : Fin T.numVertices → ℝ) v.rev) e).trans ?_
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_single v (fun b hb hne => absurd
    (Fin.rev_injective (Finset.mem_filter.1 hb).2) hne) fun h => ?_
  exact absurd (by simp) h

/-- The signs in the reversed order. -/
def reversedSign (ε : T.Simplex 3 → ℤˣ) : (reversed T).Simplex 3 → ℤˣ :=
  ε ∘ reversedSimplex.symm

variable [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) 1 W]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) W}

/-- **Reversing the order of a triangulation keeps its signs.** -/
theorem isFundamentalCycle_reversedSign [T2Space W] [CompactSpace W]
    {ε : T.Simplex 3 → ℤˣ} (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) :
    Manifold.IsFundamentalCycle o ((reversed T).signedChain (reversedSign ε)) := by
  classical
  obtain ⟨η, hη⟩ := (hT.reindex Fin.revPerm).exists_signedChain_isFundamentalCycle o
    finrank_euclideanSpace_fin
  have hpush := push_reindex_signedTuples Fin.revPerm hε hη
  suffices η = reversedSign ε from this ▸ hη
  funext s'
  obtain ⟨s, rfl⟩ := (reversedSimplex (T := T) (d := 3)).surjective s'
  simp only [reversedSign, comp_apply, Equiv.symm_apply_apply]
  have h : push Fin.revPerm.toEmbedding (signedTuples T ε)
      (Fin.revPerm.toEmbedding ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4))) =
      signedTuples (reversed T) η
        (Fin.revPerm.toEmbedding ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4))) :=
    DFunLike.congr_fun hpush _
  have hr : signedTuples (reversed T) η
      (Fin.revPerm.toEmbedding ∘ s.vertex ∘ (1 : Equiv.Perm (Fin 4))) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 4)) : ℤ) * (η (reversedSimplex s) : ℤ) := by
    rw [← signedTuples_vertex_comp η (reversedSimplex s) Fin.revPerm]
    refine congrArg _ (funext fun i => ?_)
    show (s.vertex i).rev = (reversedSimplex s).vertex i.rev
    rw [reversedSimplex_vertex, Fin.rev_rev]
  rw [hr, push_signedTuples_vertex_comp] at h
  have hsign : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin 4)) = 1 := by decide
  refine Units.ext ?_
  simpa [hsign] using h.symm

end Reversed

/-! ### The weights -/

section Weights

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]
  (T : TriangulationB W)

open Classical in
/-- The Euler weight of the dual stratum of a simplex: `1` on the boundary and `2` inside. -/
def boundaryWeight (e : Finset (Fin T.numVertices)) : ℕ :=
  if ∀ z : T.complex.stdRealization, (z : Fin T.numVertices → ℝ) ∈ closedFace e →
      T.toHomeomorph z ∈ (𝓡∂ (2 + 1)).boundary W then 1 else 2

/-- The exponent that the tetrahedron `s` gives to the edge `e` of the triangulation. -/
def edgeShare (w : T.Simplex 3 → Fin 4 → Fin 4 → ℕ) (e : Finset (Fin T.numVertices))
    (s : T.Simplex 3) : ℕ :=
  ∑ x : Fin 4 × Fin 4,
    if x.1 < x.2 ∧ ({s.vertex x.1, s.vertex x.2} : Finset (Fin T.numVertices)) = e
    then w s x.1 x.2 else 0

/-- The exponents `w` add up at every edge to its weight. -/
def IsWeighting (w : T.Simplex 3 → Fin 4 → Fin 4 → ℕ) : Prop :=
  ∀ e : T.Simplex 1, ∑ s, edgeShare T w e.1 s = boundaryWeight T e.1

end Weights

end FieldTheoryResults.Orbifold

end
