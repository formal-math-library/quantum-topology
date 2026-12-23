import Canon.Lemmas.AlgebraicTopology.SimplexCategoryGenRel
import Canon.Lemmas.CategoryTheory.Monoidal.TwoSidedBarIdentities

/-!
# The two-sided bar construction of a monoid object

For a monoid object `G` of a monoidal category `C`, a right `G`-object `Y` and a left
`G`-object `X`, the simplicial object `B(Y, G, X)` of `C` with `B_q = Y ⊗ G^{⊗ q} ⊗ X`.

* `CategoryTheory.MonObj.twoSidedBar Y G X`: the simplicial object `B(Y, G, X)`.
* `CategoryTheory.MonObj.twoSidedBarFace Y G X q i` and
  `CategoryTheory.MonObj.twoSidedBarDegeneracy Y G X q j`: its faces and degeneracies, with the
  simplicial identities between them.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Y G X : C) [MonObj G] [ModObj G X]

/-- The `i`-th face `Y ⊗ G^{⊗ (q + 1)} ⊗ X ⟶ Y ⊗ G^{⊗ q} ⊗ X` of the two-sided bar
construction, for `i : Fin (q + 2)`: the face `0` lets the first copy of `G` act on `Y` from the
right, and the face `i + 1` is the `i`-th face `barTailFace G X q i` of `G^{⊗ (q + 1)} ⊗ X`,
which multiplies two adjacent copies of `G` or, for `i = q`, lets the last copy act on `X`. -/
def twoSidedBarFace [RightModObj G Y] (q : ℕ) (i : Fin (q + 2)) :
    Y ⊗ barTail G X (q + 1) ⟶ Y ⊗ barTail G X q :=
  Fin.cases ((α_ Y G _).inv ≫ RightModObj.smul ▷ _) (fun i => Y ◁ barTailFace G X q i) i

/-- The `j`-th degeneracy `Y ⊗ G^{⊗ q} ⊗ X ⟶ Y ⊗ G^{⊗ (q + 1)} ⊗ X` of the two-sided bar
construction, for `j : Fin (q + 1)`: it inserts the unit of `G` after the first `j` copies of
`G`. -/
def twoSidedBarDegeneracy (q : ℕ) (j : Fin (q + 1)) :
    Y ⊗ barTail G X q ⟶ Y ⊗ barTail G X (q + 1) :=
  Y ◁ barTailDegeneracy G X q j

omit [ModObj G X] in
/-- The identity `s_i s_j = s_{j + 1} s_i` for `i ≤ j` of the two-sided bar construction. -/
theorem twoSidedBarDegeneracy_comp_twoSidedBarDegeneracy (q : ℕ) (i j : Fin (q + 1))
    (h : i ≤ j) :
    twoSidedBarDegeneracy Y G X q j ≫ twoSidedBarDegeneracy Y G X (q + 1) i.castSucc =
      twoSidedBarDegeneracy Y G X q i ≫ twoSidedBarDegeneracy Y G X (q + 1) j.succ :=
  barDegeneracy_comp_barDegeneracy_of_eq Y G X (twoSidedBarDegeneracy Y G X) (fun _ _ => rfl)
    q i j h

variable [RightModObj G Y]

/-- The identity `d_i d_{j + 1} = d_j d_i` for `i ≤ j` of the two-sided bar construction. -/
theorem twoSidedBarFace_comp_twoSidedBarFace (q : ℕ) (i j : Fin (q + 2)) (h : i ≤ j) :
    twoSidedBarFace Y G X (q + 1) j.succ ≫ twoSidedBarFace Y G X q i =
      twoSidedBarFace Y G X (q + 1) i.castSucc ≫ twoSidedBarFace Y G X q j :=
  barFace_comp_barFace_of_eq Y G X (twoSidedBarFace Y G X) (fun _ => rfl) (fun _ _ => rfl) q i j h

/-- The identity `d_i s_{j + 1} = s_j d_i` for `i ≤ j` of the two-sided bar construction. -/
theorem twoSidedBarDegeneracy_comp_twoSidedBarFace_of_le (q : ℕ) (i : Fin (q + 2))
    (j : Fin (q + 1)) (h : i ≤ j.castSucc) :
    twoSidedBarDegeneracy Y G X (q + 1) j.succ ≫ twoSidedBarFace Y G X (q + 1) i.castSucc =
      twoSidedBarFace Y G X q i ≫ twoSidedBarDegeneracy Y G X q j :=
  barDegeneracy_comp_barFace_of_le_of_eq Y G X (twoSidedBarFace Y G X)
    (twoSidedBarDegeneracy Y G X) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) q i j h

/-- The identity `d_i s_i = 𝟙` of the two-sided bar construction. -/
theorem twoSidedBarDegeneracy_comp_twoSidedBarFace_castSucc (q : ℕ) (i : Fin (q + 1)) :
    twoSidedBarDegeneracy Y G X q i ≫ twoSidedBarFace Y G X q i.castSucc = 𝟙 _ :=
  barDegeneracy_comp_barFace_castSucc_of_eq Y G X (twoSidedBarFace Y G X)
    (twoSidedBarDegeneracy Y G X) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) q i

/-- The identity `d_{i + 1} s_i = 𝟙` of the two-sided bar construction. -/
theorem twoSidedBarDegeneracy_comp_twoSidedBarFace_succ (q : ℕ) (i : Fin (q + 1)) :
    twoSidedBarDegeneracy Y G X q i ≫ twoSidedBarFace Y G X q i.succ = 𝟙 _ :=
  barDegeneracy_comp_barFace_succ_of_eq Y G X (twoSidedBarFace Y G X)
    (twoSidedBarDegeneracy Y G X) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) q i

/-- The identity `d_{i + 1} s_j = s_j d_i` for `j < i` of the two-sided bar construction. -/
theorem twoSidedBarDegeneracy_comp_twoSidedBarFace_of_gt (q : ℕ) (i : Fin (q + 2))
    (j : Fin (q + 1)) (h : j.castSucc < i) :
    twoSidedBarDegeneracy Y G X (q + 1) j.castSucc ≫ twoSidedBarFace Y G X (q + 1) i.succ =
      twoSidedBarFace Y G X q i ≫ twoSidedBarDegeneracy Y G X q j :=
  barDegeneracy_comp_barFace_of_gt_of_eq Y G X (twoSidedBarFace Y G X)
    (twoSidedBarDegeneracy Y G X) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) q i j h

/-- The *two-sided bar construction* `B(Y, G, X)` of a monoid object `G` of a monoidal category
`C`, a right `G`-object `Y` and a left `G`-object `X`: the simplicial object of `C` whose object
of `q`-simplices is `Y ⊗ G^{⊗ q} ⊗ X`, with `q` copies of `G`, for every `q ≥ 0`. Its faces
`d_i : B_{q + 1} ⟶ B_q`, for `0 ≤ i ≤ q + 1`, are: `d_0` lets the first copy of `G` act on `Y`
from the right; for `0 < i ≤ q`, `d_i` multiplies the `i`-th and the `(i + 1)`-st copy of `G`;
`d_{q + 1}` lets the last copy of `G` act on `X`. Its degeneracies `s_i : B_q ⟶ B_{q + 1}`, for
`0 ≤ i ≤ q`, insert the unit of `G` as a new copy of `G` after the first `i` copies. The other
simplicial operators act by composites of these, which the simplicial identities determine.
Convention: the product is bracketed to the right, `B_q = Y ⊗ (G ⊗ (⋯ ⊗ (G ⊗ X)))`, and the associators and unitors that the source suppresses are written out in the faces and degeneracies.
See more: may-geometry-iterated-loop-spaces p.53 -/
noncomputable def twoSidedBar : SimplicialObject C :=
  SimplicialObject.ofFaceDegeneracy (fun q => Y ⊗ barTail G X q) (twoSidedBarFace Y G X)
    (twoSidedBarDegeneracy Y G X) (twoSidedBarFace_comp_twoSidedBarFace Y G X)
    (twoSidedBarDegeneracy_comp_twoSidedBarFace_of_le Y G X)
    (twoSidedBarDegeneracy_comp_twoSidedBarFace_castSucc Y G X)
    (twoSidedBarDegeneracy_comp_twoSidedBarFace_succ Y G X)
    (twoSidedBarDegeneracy_comp_twoSidedBarFace_of_gt Y G X)
    (twoSidedBarDegeneracy_comp_twoSidedBarDegeneracy Y G X)

end CategoryTheory.MonObj
