/-
The 3D index of ideal triangulations.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.KnotResurgence.PeripheralCurve
import Canon.KnotResurgence.TetrahedronIndex

/-!
# The 3D index of ideal triangulations

The index of Dimofte, Gaiotto and Gukov is a formal Laurent series in `t = q ^ (1 / 2)` with
integer coefficients.  It is a sum over integer weights on the edges of an ideal triangulation of
products of tetrahedron indices, written in the symmetric form of Garoufalidis, Hodgson,
Rubinstein and Segerman.  An infinite sum of Laurent series is a `HahnSeries.SummableFamily`: the
exponents are bounded below and each exponent occurs finitely often.

## Main definitions

* `TuraevViro.GluedTetrahedra.HasIndexStructure`: index structures.
* `TuraevViro.GluedTetrahedra.IsThreeDIndex`: the index of a triangulation at a row of turning
  numbers.
* `TuraevViro.GluedTetrahedra.IsRotatedIndex`: the rotated index along a meridian.
-/

noncomputable section

open HahnSeries Finset

namespace TuraevViro

theorem card_parameterIndex (j : Fin 3) : #{s : TetEdge | s.parameterIndex = j} = 2 := by
  revert j
  decide

namespace GluedTetrahedra

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

theorem sum_edgeCount (t : T.Tet) (j : Fin 3) : ∑ e, T.edgeCount e t j = 2 := by
  classical
  rw [← card_parameterIndex j,
    Finset.card_eq_sum_card_fiberwise (f := T.edge t) (t := univ) fun _ _ => mem_univ _]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [edgeCount, Finset.filter_filter]
  exact congrArg card (Finset.filter_congr fun s _ => and_comm)

/-- An **index structure**: for every choice of a pair of opposite edges in each tetrahedron
there is a generalised angle structure, real numbers at those pairs with sum `1` in each
tetrahedron and sum `2` around each edge, which is positive at all the chosen pairs.  A
triangulation with torus cusps has one exactly when it is 1-efficient
(`ComplementaryLemmas.IndexStructure.hasIndexStructure_iff_isOneEfficient`), and one with a single cusp
exactly when its 3D index exists
(`ComplementaryLemmas.IndexStructure.hasIndexStructure_iff_exists_isThreeDIndex`).

See more: standard textbooks
Convention: angles are in units of `π`; no condition is imposed along the cusps; by Garoufalidis, Hodgson, Rubinstein and Segerman this is 1-efficiency for atoroidal manifolds (not proved). -/
def HasIndexStructure : Prop :=
  ∀ Q : T.Tet → Fin 3, ∃ α : T.Tet → Fin 3 → ℝ,
    (∀ t, ∑ j, α t j = 1) ∧ (∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * α t j = 2) ∧
      ∀ t, 0 < α t (Q t)

/-- The argument of the tetrahedron index at `t`: the row `ω` plus the edge rows weighted by
`k`. -/
def weightedRow (k : T.Edge → ℤ) (ω : T.Tet → Fin 3 → ℤ) (t : T.Tet) (j : Fin 3) : ℤ :=
  ω t j + ∑ e, k e * T.edgeCount e t j

/-- The summand of the 3D index at the edge weights `k`: `q ^ (∑ k)` times the product of the
symmetric tetrahedron indices of the weighted row. -/
def indexSummand (ω : T.Tet → Fin 3 → ℤ) (k : T.Edge → ℤ) : LaurentSeries ℤ :=
  negVarPow (2 * ∑ e, k e) *
    ∏ t, symmetricIndex (T.weightedRow k ω t 0) (T.weightedRow k ω t 1) (T.weightedRow k ω t 2)

/-- `I` is the **3D index** of a one-cusped triangulation at the row `ω` of turning numbers of a
peripheral class: whichever edge is omitted, the sum, over integer weights `k` on the edges that
vanish at it, of `q ^ (∑ k) ∏ J_Δ` at `ω` plus the `k`-combination of the edge rows converges to
`I`.  It is the index for any number of cusps, in the case of one cusp
(`TuraevViro.GluedTetrahedra.IsOneCusped.isThreeDIndex_iff_isIndexSum`).  This is the source's sum
with the Neumann–Zagier matrix, for every choice of quads and every omitted edge:
`TuraevViro.GluedTetrahedra.isThreeDIndex_iff_quadSummand`.  It exists at every row as soon as it
exists at zero, and exactly when the triangulation has an index structure:
`ComplementaryLemmas.IndexStructure.hasIndexStructure_iff_exists_isThreeDIndex`. Moves between 1-efficient
triangulations keep it at every peripheral class:
`Checks.TetrahedraMoves.exists_addEquiv_of_isMoveConnected`.

See more: ggm-resurgent-structure-quantum p.4
See more: ghrs-1-efficient-triangulations p.19
Convention: one cusp, as for a knot, where GHRS omit any one edge; for any number of cusps the index is `IsIndexSum`, which agrees here. Symmetric form `J_Δ`; `ω` is any row, in use the turning numbers of a peripheral loop, `e` times a meridian's giving the knot's `I(0, e)`; the variable is `t = q ^ (1 / 2)`. -/
def IsThreeDIndex (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) : Prop :=
  T.IsOneCusped ∧ ∀ e₀ : T.Edge, ∃ s : SummableFamily ℤ ℤ {k : T.Edge → ℤ // k e₀ = 0},
    (∀ k, s k = T.indexSummand ω k.1) ∧ s.hsum = I

/-- `I` is the **rotated index** of a one-cusped triangulation with respect to the meridian `μ`
recorded by the cusp loop `L`, a peripheral simple closed curve: the 3D indices `I(0, e)` at all
multiples `e μ`, `e ∈ ℤ`, exist and are summable, with sum `I`. These are the indices at the classes
`e μ` of the peripheral homology (`FurtherNotions.RotatedIndex.isRotatedIndex_iff_isPeripheralIndex`),
and for a hyperbolic knot the series does not depend on the triangulation: all triangulations of the
exterior that are subordinate to the Epstein–Penner decomposition have the same one.
There is at most one such series
(`TuraevViro.GluedTetrahedra.IsRotatedIndex.unique`), and there is one on every triangulation with a
strict angle structure without rotation along `μ`, as the dihedral angles of a geometric
triangulation are (`TuraevViro.GluedTetrahedra.exists_isRotatedIndex`).

See more: ggm-resurgent-structure-quantum p.4
See more: ghrs-1-efficient-triangulations p.20
Convention: as in GHRS, on a one-cusped manifold the meridian is a fixed oriented peripheral simple closed curve, for a knot in `S³` the canonical one, `Knot.Tube.IsMeridianLoop N T L`, for which `I` is `Ind^rot` of the knot and which the conjecture on it requires; the orientation of `μ` does not matter; in `t = q ^ (1 / 2)`. -/
def IsRotatedIndex (L : T.CuspLoop) (I : LaurentSeries ℤ) : Prop :=
  L.IsPeripheralCurve ∧ ∃ s : SummableFamily ℤ ℤ ℤ,
    (∀ e, T.IsThreeDIndex (fun t j => e * L.cornerCount t j) (s e)) ∧ s.hsum = I

theorem indexSummand_add_const (ω : T.Tet → Fin 3 → ℤ) (k : T.Edge → ℤ) (c : ℤ)
    (hT : Fintype.card T.Edge = Fintype.card T.Tet) :
    T.indexSummand ω (fun e => k e + c) = T.indexSummand ω k := by
  have hw : ∀ t j, T.weightedRow (fun e => k e + c) ω t j = T.weightedRow k ω t j + 2 * c := by
    intro t j
    have h2 : ∑ e, (T.edgeCount e t j : ℤ) = 2 := by exact_mod_cast T.sum_edgeCount t j
    simp only [weightedRow, add_mul, sum_add_distrib, ← mul_sum, h2]
    ring
  simp only [indexSummand, hw, symmetricIndex_add, prod_mul_distrib, prod_const, card_univ]
  have hp : negVarPow (-(2 * c)) ^ Fintype.card T.Tet = negVarPow (-(2 * c) * Fintype.card T.Tet) := by
    induction Fintype.card T.Tet with
    | zero => simp [negVarPow]
    | succ n ih => rw [pow_succ, ih, ← negVarPow_add]; push_cast; ring_nf
  rw [hp, ← mul_assoc, ← negVarPow_add, sum_add_distrib, sum_const, card_univ, hT, nsmul_eq_mul]
  congr 2
  ring

/-- The choice of the omitted edge does not matter on a one-cusped triangulation. -/
theorem isThreeDIndex_iff (h : T.IsOneCusped) (e₁ : T.Edge)
    (ω : T.Tet → Fin 3 → ℤ) (I : LaurentSeries ℤ) :
    T.IsThreeDIndex ω I ↔ ∃ s : SummableFamily ℤ ℤ {k : T.Edge → ℤ // k e₁ = 0},
      (∀ k, s k = T.indexSummand ω k.1) ∧ s.hsum = I := by
  have hT := h.2.2.1
  refine ⟨fun h' => h'.2 e₁, fun ⟨s, hs, hI⟩ => ⟨h, fun e₀ => ?_⟩⟩
  let φ : {k : T.Edge → ℤ // k e₁ = 0} ≃ {k : T.Edge → ℤ // k e₀ = 0} :=
    { toFun := fun k => ⟨fun e => k.1 e + -k.1 e₀, add_neg_cancel _⟩
      invFun := fun k => ⟨fun e => k.1 e + -k.1 e₁, add_neg_cancel _⟩
      left_inv := fun k => Subtype.ext <| funext fun e => by simp [k.2]
      right_inv := fun k => Subtype.ext <| funext fun e => by simp [k.2] }
  refine ⟨SummableFamily.Equiv φ s, fun k => ?_, by rw [SummableFamily.hsum_equiv, hI]⟩
  rw [SummableFamily.Equiv_toFun, hs]
  exact T.indexSummand_add_const ω _ _ hT

variable {T} in
theorem IsThreeDIndex.unique {ω : T.Tet → Fin 3 → ℤ} {I I' : LaurentSeries ℤ}
    (h : T.IsThreeDIndex ω I) (h' : T.IsThreeDIndex ω I') : I = I' := by
  obtain ⟨⟨-, ⟨x, -⟩, -⟩, h⟩ := h
  let e₀ : T.Edge := T.edge x.1 ⟨{0, 1}, rfl⟩
  obtain ⟨s, hs, rfl⟩ := h e₀
  obtain ⟨s', hs', rfl⟩ := h'.2 e₀
  exact congrArg SummableFamily.hsum (SummableFamily.ext fun k => (hs k).trans (hs' k).symm)

variable {T} in
theorem IsRotatedIndex.unique {L : T.CuspLoop} {I I' : LaurentSeries ℤ}
    (h : T.IsRotatedIndex L I) (h' : T.IsRotatedIndex L I') : I = I' := by
  obtain ⟨-, s, hs, rfl⟩ := h
  obtain ⟨-, s', hs', rfl⟩ := h'
  exact congrArg SummableFamily.hsum (SummableFamily.ext fun e => (hs e).unique (hs' e))

end GluedTetrahedra

end TuraevViro

end
