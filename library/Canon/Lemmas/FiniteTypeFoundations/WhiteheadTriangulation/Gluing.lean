/-
The octahedron of the Whitehead link as four tetrahedra with ordered vertices.
-/
import Canon.Hyperbolic.WhiteheadStructure
import Canon.Topology.Triangulation.NormalPath
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Four ordered tetrahedra that glue to the octahedron of the Whitehead link

The regular ideal octahedron is cut along its axis from the vertex `(0, 0, 1)` to `(0, 0, -1)`
into four tetrahedra, ordered so that the gluing of the faces of the octahedron for the Whitehead
link respects the orders.

## Main definitions and results

* `FiniteTypeFoundations.Whitehead.octGluing`, `octSign`, `isOrientation_octSign`.
* `FiniteTypeFoundations.Whitehead.kleinPoint`: the Klein coordinates of a point of a tetrahedron.
* `FiniteTypeFoundations.Whitehead.octPoint`: the point of the glued space of a point of the
  octahedron; `toSpace_eq_octPoint`, `octPoint_eq_of_rule`.
* `FiniteTypeFoundations.Whitehead.toSpace_vertex`: the glued space has two vertices.
-/

noncomputable section

namespace FiniteTypeFoundations.Whitehead

/-! ### The gluing -/

/-- The pairing of the sixteen triangles. -/
def octPartner (a : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  ![![(2, 0), (3, 0), (3, 3), (1, 3)], ![(2, 1), (3, 1), (2, 3), (0, 3)],
    ![(0, 0), (1, 0), (3, 2), (1, 2)], ![(0, 1), (1, 1), (2, 2), (0, 2)]] a.1 a.2

/-- **Four ordered tetrahedra glued as the octahedron of the Whitehead link.** -/
abbrev octGluing : OrderedGluing where
  numTet := 4
  partner := octPartner
  partner_partner := by decide
  partner_ne := by decide

/-- The signs of the four tetrahedra. -/
def octSign : Fin octGluing.numTet → ℤ :=
  ![1, -1, -1, 1]

/-- The signs orient the gluing. -/
theorem isOrientation_octSign : octGluing.IsOrientation octSign := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ### Coordinates -/

/-- The six vertices of the octahedron as an axis and a sign. -/
def axisOf : Fin 6 → Fin 3 :=
  ![0, 0, 1, 1, 2, 2]

/-- The sign of a vertex of the octahedron. -/
def signOf : Fin 6 → ℤˣ :=
  ![1, -1, 1, -1, 1, -1]

/-- The vertex of the octahedron at each vertex of each tetrahedron. -/
def octVertex : Fin 4 → Fin 4 → Fin 6 :=
  ![![4, 5, 2, 0], ![4, 5, 2, 1], ![4, 5, 1, 3], ![4, 5, 0, 3]]

/-- The Klein coordinates of the point with barycentric coordinates `x` of a tetrahedron. -/
def kleinPoint : Fin 4 → (Fin 4 → ℝ) → Fin 3 → ℝ :=
  ![fun x => ![x 3, x 2, x 0 - x 1], fun x => ![-x 3, x 2, x 0 - x 1],
    fun x => ![-x 2, -x 3, x 0 - x 1], fun x => ![x 2, -x 3, x 0 - x 1]]

/-- The vertices are where they are said to be. -/
theorem kleinPoint_single (t i : Fin 4) :
    kleinPoint t (Pi.single i 1) =
      Pi.single (axisOf (octVertex t i)) ((signOf (octVertex t i) : ℤ) : ℝ) := by
  funext j
  fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [kleinPoint, octVertex, axisOf, signOf, Pi.single, Function.update]

/-- The points of the tetrahedra lie in the octahedron. -/
theorem sum_abs_kleinPoint_le (t : Fin 4) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    ∑ j, |kleinPoint t x j| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  simp only [Fin.sum_univ_four] at h1
  have := h0 0
  have := h0 1
  have := h0 2
  have := h0 3
  fin_cases t <;> simp [kleinPoint, Fin.sum_univ_three, abs_of_nonneg, *] <;>
    rcases abs_cases (x 0 - x 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- The two coordinates across the axis, in the order of the vertices `2` and `3`. -/
def barycentric (a b c : ℝ) : Fin 4 → ℝ :=
  ![(1 - a - b + c) / 2, (1 - a - b - c) / 2, a, b]

/-- These are barycentric coordinates on the octahedron. -/
theorem barycentric_mem {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b + |c| ≤ 1) :
    barycentric a b c ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, ?_⟩
  · have := neg_abs_le c
    have := le_abs_self c
    fin_cases i <;> simp [barycentric] <;> linarith
  · simp [barycentric, Fin.sum_univ_four]
    ring

open Classical in
/-- The tetrahedron of a point, by the signs of its first two coordinates. -/
def octTet (k : Fin 3 → ℝ) : Fin 4 :=
  if 0 ≤ k 0 then (if 0 ≤ k 1 then 0 else 3) else (if 0 ≤ k 1 then 1 else 2)

/-- The barycentric coordinates of a point in its tetrahedron. -/
def octBary (k : Fin 3 → ℝ) : Fin 4 → ℝ :=
  if octTet k = 0 ∨ octTet k = 1 then barycentric |k 1| |k 0| (k 2)
  else barycentric |k 0| |k 1| (k 2)

/-- They lie in the standard simplex. -/
theorem octBary_mem {k : Fin 3 → ℝ} (hk : ∑ j, |k j| ≤ 1) :
    octBary k ∈ stdSimplex ℝ (Fin 4) := by
  rw [Fin.sum_univ_three] at hk
  unfold octBary
  split <;> exact barycentric_mem (abs_nonneg _) (abs_nonneg _) (by linarith)

/-- The octahedron in Klein coordinates, with its vertices. -/
def Octahedron : Type :=
  {k : Fin 3 → ℝ // ∑ j, |k j| ≤ 1}

/-- The point of the glued space of a point of the octahedron. -/
def octPoint (k : Octahedron) : octGluing.Space :=
  octGluing.toSpace (octTet k.1) ⟨octBary k.1, octBary_mem k.2⟩

/-- A gluing step along a triangle. -/
theorem toSpace_eq_of_partner {t t' i i' : Fin 4} (hp : octPartner (t, i) = (t', i'))
    (x y : stdSimplex ℝ (Fin 4)) (hx : x.1 i = 0)
    (hy : ∀ j : Fin 3, y.1 (i'.succAbove j) = x.1 (i.succAbove j)) :
    octGluing.toSpace t x = octGluing.toSpace t' y := by
  refine Quot.sound ⟨i, hx, ?_, ?_⟩
  · show t' = (octPartner (t, i)).1
    rw [hp]
  · show ∀ j : Fin 3, y.1 ((octPartner (t, i)).2.succAbove j) = _
    rw [hp]
    exact hy

/-- The barycentric coordinates are recovered from the Klein coordinates. -/
theorem barycentric_eq (x : stdSimplex ℝ (Fin 4)) :
    barycentric (x.1 2) (x.1 3) (x.1 0 - x.1 1) = x.1 := by
  have h := x.2.2
  simp only [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [barycentric] <;> linarith

/-- **A point of a tetrahedron and the point of the octahedron with its coordinates are one point
of the glued space.** -/
theorem toSpace_eq_octPoint (t : Fin 4) (x : stdSimplex ℝ (Fin 4)) (k : Octahedron)
    (hk : k.1 = kleinPoint t x.1) : octGluing.toSpace t x = octPoint k := by
  have h2 := x.2.1 2
  have h3 := x.2.1 3
  have hb := barycentric_eq x
  have hsum := x.2.2
  simp only [Fin.sum_univ_four] at hsum
  let swap : stdSimplex ℝ (Fin 4) :=
    ⟨barycentric (x.1 3) (x.1 2) (x.1 0 - x.1 1), barycentric_mem h3 h2 (by
      rcases abs_cases (x.1 0 - x.1 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
        linarith [x.2.1 0, x.2.1 1])⟩
  have hswap : ∀ i, swap.1 i = ![x.1 0, x.1 1, x.1 3, x.1 2] i := by
    intro i
    fin_cases i <;> simp [swap, barycentric] <;> linarith
  have key : ∀ (t' : Fin 4) (y : stdSimplex ℝ (Fin 4)), octTet (kleinPoint t x.1) = t' →
      octBary (kleinPoint t x.1) = y.1 → octPoint k = octGluing.toSpace t' y := by
    intro t' y e e'
    unfold octPoint
    have : (⟨octBary k.1, octBary_mem k.2⟩ : stdSimplex ℝ (Fin 4)) = y := Subtype.ext ((congrArg octBary hk).trans e')
    rw [this, show octTet k.1 = t' from (congrArg octTet hk).trans e]
  fin_cases t
  · refine (key 0 x ?_ ?_).symm
    · simp [octTet, kleinPoint, h2, h3]
    · simp [octBary, octTet, kleinPoint, h2, h3, abs_of_nonneg, hb]
  · rcases h3.eq_or_lt with e | e
    · rw [toSpace_eq_of_partner (i := 3) (t' := 0) (i' := 3) rfl x x e.symm fun _ => rfl]
      refine (key 0 x ?_ ?_).symm
      · simp [octTet, kleinPoint, h2, ← e]
      · simp [octBary, octTet, kleinPoint, h2, ← e, abs_of_nonneg]
        rw [e, hb]
    · refine (key 1 x ?_ ?_).symm
      · simp [octTet, kleinPoint, h2, e]
      · simp [octBary, octTet, kleinPoint, h2, e.not_ge, abs_of_nonneg, h3, hb]
  · rcases h2.eq_or_lt with e | e <;> rcases h3.eq_or_lt with e' | e'
    · rw [toSpace_eq_of_partner (i := 2) (t' := 3) (i' := 2) rfl x x e.symm fun _ => rfl,
        toSpace_eq_of_partner (i := 3) (t' := 0) (i' := 2) rfl x x e'.symm ?_]
      · refine (key 0 x ?_ ?_).symm
        · simp [octTet, kleinPoint, ← e, ← e']
        · simp [octBary, octTet, kleinPoint, ← e, ← e']
          conv_rhs => rw [← hb, ← e, ← e']
      · intro j
        fin_cases j <;> simp [Fin.succAbove, ← e, ← e']
    · rw [toSpace_eq_of_partner (i := 2) (t' := 3) (i' := 2) rfl x x e.symm fun _ => rfl]
      refine (key 3 x ?_ ?_).symm
      · simp [octTet, kleinPoint, ← e, e']
      · simp [octBary, octTet, kleinPoint, e.symm, e'.not_ge, abs_of_nonneg, h3]
        rw [e, hb]
    · rw [toSpace_eq_of_partner (i := 3) (t' := 1) (i' := 2) rfl x swap e'.symm ?_]
      · refine (key 1 swap ?_ ?_).symm
        · simp [octTet, kleinPoint, ← e', e]
        · simp [octBary, octTet, kleinPoint, ← e', e, abs_of_nonneg, h2, swap]
      · intro j
        fin_cases j <;> simp [hswap, Fin.succAbove]
    · refine (key 2 x ?_ ?_).symm
      · simp [octTet, kleinPoint, e.not_ge, e'.not_ge]
      · simp [octBary, octTet, kleinPoint, e.not_ge, e'.not_ge, abs_of_nonneg, h2, h3, hb]
  · rcases h3.eq_or_lt with e | e
    · rw [toSpace_eq_of_partner (i := 3) (t' := 0) (i' := 2) rfl x swap e.symm ?_]
      · refine (key 0 swap ?_ ?_).symm
        · simp [octTet, kleinPoint, h2, ← e]
        · simp [octBary, octTet, kleinPoint, h2, ← e, abs_of_nonneg, swap]
      · intro j
        fin_cases j <;> simp [hswap, Fin.succAbove]
    · refine (key 3 x ?_ ?_).symm
      · simp [octTet, kleinPoint, h2, e]
      · simp [octBary, octTet, kleinPoint, h2, e.not_ge, abs_of_nonneg, h3, hb]

/-- The rule of the gluing of the face `ε` of the octahedron, in Klein coordinates. -/
def faceRule (ε : Fin 3 → ℤˣ) (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((ε 2 : ℤ) : ℝ) * k 1, -(((ε 0 * ε 1 : ℤˣ) : ℤ) : ℝ) * k 0,
    -(((ε 0 * ε 1 * ε 2 : ℤˣ) : ℤ) : ℝ) * k 2]

/-- The signs of the outer triangle `(t, i)`, `i` one of `0` and `1`. -/
def outerSign : Fin 4 → Fin 2 → Fin 3 → ℤˣ :=
  ![![![1, 1, -1], ![1, 1, 1]], ![![-1, 1, -1], ![-1, 1, 1]],
    ![![-1, -1, -1], ![-1, -1, 1]], ![![1, -1, -1], ![1, -1, 1]]]

/-- Every vector of three signs is that of an outer triangle. -/
theorem exists_outerSign_eq : ∀ ε : Fin 3 → ℤˣ, ∃ t i, outerSign t i = ε := by
  decide

/-- An outer triangle is glued by the rule of its face. -/
theorem kleinPoint_partner (t : Fin 4) (i : Fin 2) (x y : stdSimplex ℝ (Fin 4))
    (hx : x.1 (Fin.castLE (by norm_num) i) = 0)
    (hy : ∀ j : Fin 3, y.1 ((octPartner (t, Fin.castLE (by norm_num) i)).2.succAbove j) =
      x.1 ((Fin.castLE (by norm_num) i : Fin 4).succAbove j)) :
    kleinPoint (octPartner (t, Fin.castLE (by norm_num) i)).1 y.1 =
      faceRule (outerSign t i) (kleinPoint t x.1) := by
  have hs := x.2.2
  have ht := y.2.2
  simp only [Fin.sum_univ_four] at hs ht
  have e0 := hy 0
  have e1 := hy 1
  have e2 := hy 2
  fin_cases t <;> fin_cases i <;>
    simp [octPartner, Fin.succAbove] at hx e0 e1 e2 <;>
    funext j <;> fin_cases j <;>
    simp [octPartner, kleinPoint, faceRule, outerSign] <;> linarith

/-- A point of the face `ε` of the octahedron has a representative on the outer triangle. -/
theorem exists_outer (ε : Fin 3 → ℤˣ) (k : Octahedron)
    (hk : ((ε 0 : ℤ) : ℝ) * k.1 0 + ((ε 1 : ℤ) : ℝ) * k.1 1 + ((ε 2 : ℤ) : ℝ) * k.1 2 = 1) :
    ∃ (t : Fin 4) (i : Fin 2) (x : stdSimplex ℝ (Fin 4)), outerSign t i = ε ∧
      x.1 (Fin.castLE (by norm_num) i) = 0 ∧ kleinPoint t x.1 = k.1 := by
  obtain ⟨t, i, rfl⟩ := exists_outerSign_eq ε
  have h : |k.1 0| + |k.1 1| + |k.1 2| ≤ 1 := by simpa [Fin.sum_univ_three] using k.2
  have a0 := abs_le.1 (le_of_eq (rfl : |k.1 0| = |k.1 0|))
  have a1 := abs_le.1 (le_of_eq (rfl : |k.1 1| = |k.1 1|))
  have a2 := abs_le.1 (le_of_eq (rfl : |k.1 2| = |k.1 2|))
  refine ⟨t, i, ⟨![barycentric |k.1 1| |k.1 0| (k.1 2), barycentric |k.1 1| |k.1 0| (k.1 2),
    barycentric |k.1 0| |k.1 1| (k.1 2), barycentric |k.1 0| |k.1 1| (k.1 2)] t, ?_⟩, rfl, ?_⟩
  · fin_cases t <;> exact barycentric_mem (abs_nonneg _) (abs_nonneg _) (by linarith)
  · fin_cases t <;> fin_cases i <;> simp [outerSign] at hk <;>
      refine ⟨?_, ?_⟩ <;>
      first
      | (simp [barycentric]; linarith)
      | (funext j; fin_cases j <;> simp [kleinPoint, barycentric] <;> linarith)

/-- **Points identified by the gluing of the octahedron are one point of the glued space.** -/
theorem octPoint_eq_of_rule {k k' : Octahedron} (ε : Fin 3 → ℤˣ)
    (hk : ((ε 0 : ℤ) : ℝ) * k.1 0 + ((ε 1 : ℤ) : ℝ) * k.1 1 + ((ε 2 : ℤ) : ℝ) * k.1 2 = 1)
    (hk' : k'.1 = faceRule ε k.1) : octPoint k = octPoint k' := by
  obtain ⟨t, i, x, rfl, hx, hxk⟩ := exists_outer ε k hk
  have hmem : ∀ (i₀ i' : Fin 4), x.1 i₀ = 0 →
      i'.insertNth (0 : ℝ) (fun j => x.1 (i₀.succAbove j)) ∈ stdSimplex ℝ (Fin 4) := by
    intro i₀ i' h0
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.succAboveCases i' ?_ (fun j => ?_) j
      · simp
      · simpa using x.2.1 _
    · rw [Fin.sum_univ_succAbove _ i']
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
      have := x.2.2
      rwa [Fin.sum_univ_succAbove _ i₀, h0, zero_add] at this
  let i₀ : Fin 4 := Fin.castLE (by norm_num) i
  let y : stdSimplex ℝ (Fin 4) := ⟨_, hmem i₀ (octPartner (t, i₀)).2 hx⟩
  rw [← toSpace_eq_octPoint t x k hxk.symm,
    ← toSpace_eq_octPoint (octPartner (t, i₀)).1 y k' ?_]
  · refine toSpace_eq_of_partner (i := i₀) (t' := (octPartner (t, i₀)).1)
      (i' := (octPartner (t, i₀)).2) rfl x y hx fun j => ?_
    simp [y]
  · rw [hk', ← hxk]
    exact (kleinPoint_partner t i x y hx fun j => by simp [y, i₀]).symm

/-- The class of a vertex of a tetrahedron: `0` on the axis, `1` at the other four. -/
def vertexClass : Fin 4 → Fin 2 :=
  ![0, 0, 1, 1]

/-- A vertex of a tetrahedron glued to another. -/
theorem toSpace_vertex_step (t i : Fin 4) (j : Fin 3) :
    octGluing.toSpace t (stdSimplex.vertex (i.succAbove j)) =
      octGluing.toSpace (octPartner (t, i)).1
        (stdSimplex.vertex ((octPartner (t, i)).2.succAbove j)) :=
  toSpace_eq_of_partner (i := i) (t' := (octPartner (t, i)).1) (i' := (octPartner (t, i)).2) rfl
    _ _
    (by simp [(Fin.succAbove_ne i j).symm])
    fun l => by simp [Pi.single_apply, Fin.succAbove_right_injective.eq_iff]

/-- **The glued space has two vertices.** -/
theorem toSpace_vertex (t i : Fin 4) :
    octGluing.toSpace t (stdSimplex.vertex i) =
      octGluing.toSpace 0 (stdSimplex.vertex (![0, 2] (vertexClass i))) := by
  have s := toSpace_vertex_step
  have a10 : octGluing.toSpace 1 (stdSimplex.vertex 0) = octGluing.toSpace 0 (stdSimplex.vertex 0) :=
    (s 0 3 0).symm
  have a20 : octGluing.toSpace 2 (stdSimplex.vertex 0) = octGluing.toSpace 0 (stdSimplex.vertex 0) :=
    (s 1 2 0).symm.trans a10
  have a11 : octGluing.toSpace 1 (stdSimplex.vertex 1) = octGluing.toSpace 0 (stdSimplex.vertex 0) :=
    (s 1 0 0).trans a20
  have a01 : octGluing.toSpace 0 (stdSimplex.vertex 1) = octGluing.toSpace 0 (stdSimplex.vertex 0) :=
    (s 0 3 1).trans a11
  have b12 : octGluing.toSpace 1 (stdSimplex.vertex 2) = octGluing.toSpace 0 (stdSimplex.vertex 2) :=
    (s 0 3 2).symm
  have b22 : octGluing.toSpace 2 (stdSimplex.vertex 2) = octGluing.toSpace 0 (stdSimplex.vertex 2) :=
    (s 1 0 1).symm.trans b12
  have b13 : octGluing.toSpace 1 (stdSimplex.vertex 3) = octGluing.toSpace 0 (stdSimplex.vertex 2) :=
    (s 1 2 2).trans b22
  have b23 : octGluing.toSpace 2 (stdSimplex.vertex 3) = octGluing.toSpace 0 (stdSimplex.vertex 2) :=
    (s 1 0 2).symm.trans b13
  have b32 : octGluing.toSpace 3 (stdSimplex.vertex 2) = octGluing.toSpace 0 (stdSimplex.vertex 2) :=
    (s 0 1 1).symm
  fin_cases t <;> fin_cases i
  · rfl
  · exact a01
  · rfl
  · exact (s 0 2 2).trans b32
  · exact a10
  · exact a11
  · exact b12
  · exact b13
  · exact a20
  · exact (s 1 2 1).symm.trans a11
  · exact b22
  · exact b23
  · exact (s 0 2 0).symm
  · exact (s 0 2 1).symm.trans a01
  · exact b32
  · exact (s 2 2 2).symm.trans b23

end FiniteTypeFoundations.Whitehead

end
