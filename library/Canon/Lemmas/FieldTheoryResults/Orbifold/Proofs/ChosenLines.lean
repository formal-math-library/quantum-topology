import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerLabel

/-!
# The colour of a coupon for every choice of lines

The dual foam of a triangulation has a disc around every edge.  When the discs are removed, the
power of `ψ` on a disc moves to a line that bounds it.  At the coupon of a tetrahedron two lines
bound the disc of an edge, and it does not matter which of them carries the power.

## Main results

* `FieldTheoryResults.Orbifold.tetrahedronLabel_eq_foldr`: the colour of the coupon from any choice of lines.
-/

open CategoryTheory MonoidalCategory DefectTQFT DGGPR BordismB

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The label of a tetrahedron with a power of `ψ` on a line for each member of `L`. -/
theorem foldr_insertOnLeg (ε : ℤˣ) (n : Fin 4 → Fin 4 → ℕ) (L : List (Fin 4 × Fin 3)) :
    L.foldr (fun l => insertOnLeg D ε l.1
        (regionWeight D l.2 ^ n (edgeStart l.1 l.2) (edgeEnd l.1 l.2) : End D.T))
      (if ε = 1 then D.alpha else D.alphaBar) =
    couponLabel D ε ((L.map fun l => (edgeStart l.1 l.2, edgeEnd l.1 l.2)).map fun e =>
      edgeExponent e.1 e.2 (n e.1 e.2)).sum := by
  induction L with
  | nil =>
    have h : rowWeight D 0 = 𝟙 (D.T ⊗ D.T) := by simp [rowWeight, lineWeight, End.one_def]
    simp [couponLabel, orientedCoupon, weightedCoupon, lowRow, highRow, Row.single_zero, h]
  | cons l L ih =>
    rw [List.foldr_cons, ih, ← couponLabel_add_edge, List.map_cons, List.map_cons, List.sum_cons,
      add_comm]

variable {S S' : ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  (t : BordismTriangulation W τ τ')

/-- **The colour of a coupon of the dual graph** for every choice of lines.  The label
`DefectTQFT.SpecialOrbifoldDatum.tetrahedronLabel` is `α` or `ᾱ` with the power of `ψ` of every disc
around the tetrahedron on one of the two lines at the coupon that bound the disc.  The choice `L`
names, for each of the six edges, the face that the line crosses and the side of the line on which
the disc lies. -/
theorem tetrahedronLabel_eq_foldr
    (owner : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 3)
    (s : t.toTriangulation.Simplex 3) {L : List (Fin 4 × Fin 3)}
    (hL : (L.map fun l => (edgeStart l.1 l.2, edgeEnd l.1 l.2)).Perm
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]) :
    D.tetrahedronLabel t owner s = Arrow.mk (L.foldr (fun l => insertOnLeg D (t.sign s) l.1
        (regionWeight D l.2 ^ ownerExponent t owner s (edgeStart l.1 l.2) (edgeEnd l.1 l.2) :
          End D.T))
      (if t.sign s = 1 then D.alpha else D.alphaBar)) := by
  rw [tetrahedronLabel_eq, foldr_insertOnLeg, (hL.map _).sum_eq]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [edgeExponent, ownerExponent]

end FieldTheoryResults.Orbifold

end
