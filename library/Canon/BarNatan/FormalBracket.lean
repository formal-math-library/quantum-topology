/-
The formal Khovanov bracket of an oriented tangle diagram, as a sum over the vertices of the cube.
-/
import Canon.BarNatan.Bracket

/-!
# The formal Khovanov bracket, flattened over the vertices of the cube

The cube of an oriented tangle diagram `T` with `n` numbered crossings has the smoothings of `T`
at its vertices, the strings in `{0, 1}ⁿ`, and along each edge the cobordism with a saddle at the
crossing whose smoothing changes, with a sign.  Flattening the cube gives the formal Khovanov
bracket `[[T]]`: in each degree the formal direct sum of the smoothings at the vertices of one
height, with the matrix of the signed edge cobordisms as differential.

Here the formal direct sum in a degree is indexed by the vertices of that height themselves, so
that the complex depends on the diagram alone.  `BarNatan.khovanovBracket` lists the vertices of
each height in a column by an auxiliary order, and it is isomorphic to the complex of this file
(tested in `Canon.BarNatan.FormalBracket.Sanity`).

## Main definitions

* `BarNatan.OrientedTangleDiagram.bracketSum`, `BarNatan.OrientedTangleDiagram.bracketMatrix`:
  the chain objects of the flattening of the cube of a diagram, and the matrices of the signed
  edge cobordisms between them.
* `BarNatan.formalBracket`: the formal Khovanov bracket of an oriented tangle diagram.
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool}

namespace OrientedTangleDiagram

/-- The chain object in degree `r` of the flattening of the cube of the oriented tangle diagram
`T` with `n₋` negative crossings: the formal direct sum, indexed by the vertices of the cube of
height `r + n₋`, of the smoothings of `T` at these vertices. -/
noncomputable def bracketSum (T : OrientedTangleDiagram s) (r : ℤ) :
    Mat_ (Free ℤ (Cob3 s.length)) :=
  ⟨{v : T.State // (cubeHeight v : ℤ) = r + T.numNegative},
    fun v => Cob3.freeOf (T.smoothing v.1)⟩

/-- The matrix of the signed edge cobordisms from the chain object in degree `r` to the chain
object in degree `r'`: its entry from a vertex `α` to a vertex `β` is the cobordism of the edge
of the cube from `α` to `β` with the sign of that edge, for the crossings in the order of their
numbers, and zero when there is no edge from `α` to `β`. -/
noncomputable def bracketMatrix (T : OrientedTangleDiagram s) (r r' : ℤ) :
    T.bracketSum r ⟶ T.bracketSum r' :=
  fun α β => cubeEdge T.cubeFreeMap inferInstance α.1 β.1

/-- The matrix of the signed edge cobordisms between two degrees that are not consecutive is
zero: an edge of the cube raises the height by one. -/
theorem bracketMatrix_eq_zero (T : OrientedTangleDiagram s) {r r' : ℤ} (h : r + 1 ≠ r') :
    T.bracketMatrix r r' = 0 := by
  ext α β
  refine cubeEdge_eq_zero _ _ fun hE => h ?_
  have hα : (cubeHeight α.1 : ℤ) = r + T.numNegative := α.2
  have hβ : (cubeHeight β.1 : ℤ) = r' + T.numNegative := β.2
  rw [hE.2] at hβ
  push_cast at hβ
  omega

/-- Two matrices of signed edge cobordisms compose to zero: the square faces of the cube of a
tangle diagram commute, and the two ways around a square face carry opposite signs. -/
theorem bracketMatrix_comp (T : OrientedTangleDiagram s) (r r' r'' : ℤ) :
    T.bracketMatrix r r' ≫ T.bracketMatrix r' r'' = 0 := by
  by_cases h : r + 1 = r'
  · ext α γ
    change ∑ β : {v : T.State // (cubeHeight v : ℤ) = r' + T.numNegative},
      cubeEdge T.cubeFreeMap inferInstance α.1 β.1 ≫
        cubeEdge T.cubeFreeMap inferInstance β.1 γ.1 = 0
    rw [← cubeEdge_comp_sum T.cubeFreeMap T.cubeFreeMap_comm inferInstance α.1 γ.1,
      ← Finset.sum_subtype (Finset.univ.filter fun v : T.State =>
        (cubeHeight v : ℤ) = r' + T.numNegative) (by simp)
        (fun v => cubeEdge T.cubeFreeMap inferInstance α.1 v ≫
          cubeEdge T.cubeFreeMap inferInstance v γ.1)]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    have hE : ¬ IsCubeEdge α.1 v := by
      intro hE
      apply hv
      have hα : (cubeHeight α.1 : ℤ) = r + T.numNegative := α.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hE.2]
      push_cast
      omega
    rw [cubeEdge_eq_zero _ _ hE, Limits.zero_comp]
  · rw [T.bracketMatrix_eq_zero h, Limits.zero_comp]

/-- The chain objects of the flattening of the cube of a diagram with `n` crossings are zero
outside the degrees `-n₋, …, n - n₋`: the cube has no vertex of negative height or of height
above `n`. -/
theorem exists_isZero_bracketSum (T : OrientedTangleDiagram s) :
    ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → Limits.IsZero (T.bracketSum r) := by
  refine ⟨-T.numNegative, (T.numCrossings : ℤ) - T.numNegative, fun r hr => ?_⟩
  have : IsEmpty (T.bracketSum r).ι :=
    ⟨fun v => by
      have h1 := cubeHeight_le v.1
      have h2 : (cubeHeight v.1 : ℤ) = r + T.numNegative := v.2
      rw [Fintype.card_fin] at h1
      omega⟩
  exact isZero_of_isEmpty (T.bracketSum r)

end OrientedTangleDiagram

/-- The **formal Khovanov bracket** `[[T]]` of an oriented tangle diagram `T` with `n` numbered
crossings, `n₋` of them negative: the complex obtained by flattening the cube of `T`, whose
vertices, the strings in `{0, 1}ⁿ`, carry the smoothings of `T` and whose edges carry the
cobordisms between them.  The height of a vertex is the number of its coordinates equal to `1`.

* The chain object in degree `r` is the formal direct sum, indexed by the vertices of height
  `r + n₋`, of the smoothings of `T` at these vertices; it is the empty sum when there is no
  such vertex.
* The differential from degree `r` to degree `r + 1` is the matrix whose entry from a vertex `α`
  to a vertex `β` is the cobordism of the edge from `α` to `β`, when `β` is `α` with one
  coordinate `c` changed from `0` to `1`: a saddle at the crossing `c` and a product elsewhere,
  multiplied by `(-1)^m`, where `m` is the number of crossings before `c` at which `α` has `1`.
  The entry is zero when there is no edge from `α` to `β`.

It is a complex over the additive closure of the category whose objects are the smoothings with
the ends of `T` and whose morphisms are the formal `ℤ`-linear combinations of cobordisms.

See more: bar-natan-tangles-cobordisms p.6
See more: bar-natan-tangles-cobordisms p.7
See more: bar-natan-tangles-cobordisms p.6
See more: bar-natan-tangles-cobordisms p.7
Convention: a link diagram is a tangle diagram without ends (`s = []`); the crossings are numbered from `0` by `Fin n`; the complex is indexed by all the integers, with the empty sum, a zero object, in the degrees outside `-n₋, …, n - n₋`; formal sums of cobordisms have integer coefficients. -/
noncomputable def formalBracket (T : OrientedTangleDiagram s) :
    Kom (Mat_ (Free ℤ (Cob3 s.length))) :=
  ⟨{ X := T.bracketSum
     d := T.bracketMatrix
     shape := fun _ _ h => T.bracketMatrix_eq_zero h
     d_comp_d' := fun r r' r'' _ _ => T.bracketMatrix_comp r r' r'' },
    T.exists_isZero_bracketSum⟩

end BarNatan
