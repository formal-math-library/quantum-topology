/-
Colourings of the boundary of the 5-simplex by the pointed category of a bicharacter.
-/
import Canon.Lemmas.CraneYetter.Colouring
import Canon.Lemmas.CraneYetter.Pointed
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedSemisimple
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# The boundary of the 5-simplex and the pointed category

The boundary of the 5-simplex is the complex on the vertices `0, …, 5` whose faces are the
non-empty proper sets of vertices; it triangulates a 4-sphere, with six 4-simplices, the
one omitting the vertex `a` of sign `(-1) ^ a`. For the pointed category of a bicharacter
`b` on a finite abelian group `G`:

* a colouring is a function `g` on the 20 triangles with
  `g(xyz) + g(wxz) = g(wyz) + g(wxy)` on every tetrahedron `w < x < y < z`, and it is
  determined by its values on the ten triangles that contain the vertex `0`, which are
  arbitrary: there are `|G| ^ 10` colourings
  (`CraneYetter.simplexBoundaryB.natCard_colouring`);
* the product over the six 4-simplices of the crossings `b(g₀₁₂, g₂₃₄)`, inverted on those
  of sign `-1`, is `1` (`CraneYetter.simplexBoundaryB.finprod_crossing`): the two relations
  of the tetrahedra `0123` and `2345` make the six factors cancel.
-/

namespace CraneYetter

namespace simplexBoundaryB

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open TriangulationB.simplexBoundaryB

/-- The complex of the boundary of the 5-simplex, on the ordered vertices `0, …, 5`. -/
abbrev complex : PreAbstractSimplicialComplex (Fin 6) :=
  (TriangulationB.simplexBoundaryB 4).complex.toPreAbstractSimplicialComplex

/-- A non-empty set of at most four vertices is a face of the boundary of the 5-simplex. -/
theorem mem_faces {s : Finset (Fin 6)} (hs : s.Nonempty) (hc : s.card ≤ 4) :
    s ∈ complex.faces := by
  refine ⟨hs, fun h => ?_⟩
  rw [h, Finset.card_univ, Fintype.card_fin] at hc
  exact absurd hc (by decide)

/-- The ordered edge with given vertices. -/
def edge (x y : Fin 6) (hxy : x < y) : complex.OrdEdge :=
  ⟨(x, y), hxy, mem_faces (Finset.insert_nonempty _ _) (Finset.card_le_two.trans (by decide))⟩

/-- The ordered triangle with given vertices. -/
def tri (x y z : Fin 6) (hxy : x < y) (hyz : y < z) : complex.OrdTriangle :=
  ⟨(x, y, z), hxy, hyz,
    mem_faces (Finset.insert_nonempty _ _) (Finset.card_le_three.trans (by decide))⟩

/-- The ordered tetrahedron with given vertices. -/
def tet (w x y z : Fin 6) (hwx : w < x) (hxy : x < y) (hyz : y < z) : complex.OrdTetrahedron :=
  ⟨(w, x, y, z), hwx, hxy, hyz,
    mem_faces (Finset.insert_nonempty _ _) (Finset.card_le_four.trans (by decide))⟩

/-- The boundary of the 5-simplex has six vertices. -/
theorem ncard_vertices :
    Set.ncard {v : Fin 6 | ({v} : Finset (Fin 6)) ∈ complex.faces} = 6 := by
  have h : {v : Fin 6 | ({v} : Finset (Fin 6)) ∈ complex.faces} = Set.univ :=
    Set.eq_univ_of_forall fun v =>
      mem_faces (Finset.singleton_nonempty v) (by rw [Finset.card_singleton]; decide)
  rw [h, Set.ncard_univ, Nat.card_fin]

/-- The boundary of the 5-simplex has fifteen edges. -/
theorem natCard_ordEdge : Nat.card complex.OrdEdge = 15 := by
  have e : complex.OrdEdge ≃ {p : Fin 6 × Fin 6 // p.1 < p.2} :=
    { toFun := fun e => ⟨e.1, e.2.1⟩
      invFun := fun p => edge p.1.1 p.1.2 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

section Pointed

universe v u

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  {ι : G → G → G → Type*}
  (B : ∀ x y z : G, Module.Basis (ι x y z) k
    ((Pointed.mk x : Pointed b) ⊗ Pointed.mk y ⟶ Pointed.mk z))

/-- The value of a function on the triangles at the triangle `x < y < z`, and `0` at other
triples. -/
def value (f : complex.OrdTriangle → G) (x y z : Fin 6) : G :=
  if h : x < y ∧ y < z then f (tri x y z h.1 h.2) else 0

/-- A function on the triangles in terms of its values. -/
theorem eq_value (f : complex.OrdTriangle → G) (σ : complex.OrdTriangle) :
    f σ = value f σ.1.1 σ.1.2.1 σ.1.2.2 := by
  unfold value
  rw [dif_pos ⟨σ.2.1, σ.2.2.1⟩]
  rfl

include B in
/-- The relation of a tetrahedron `w < x < y < z` between the values of a colouring. -/
theorem value_add_value (c : Colouring complex G ι) {w x y z : Fin 6} (hwx : w < x)
    (hxy : x < y) (hyz : y < z) :
    value c.face x y z + value c.face w x z = value c.face w y z + value c.face w x y := by
  have h := face_add_face_pointed B c (tet w x y z hwx hxy hyz)
  unfold value
  rw [dif_pos ⟨hxy, hyz⟩, dif_pos ⟨hwx, hxy.trans hyz⟩, dif_pos ⟨hwx.trans hxy, hyz⟩,
    dif_pos ⟨hwx, hxy⟩]
  exact h

/-- The six 4-simplices of the boundary of the 5-simplex: the one omitting the vertex `a`,
for each vertex `a`. -/
noncomputable def fourSimplexEquiv : Fin 6 ≃ complex.OrdFourSimplex :=
  (facetEquiv 4).trans ordFourSimplexEquiv

/-- The labels of the triangles `012` and `234` of the 4-simplex omitting the vertex `a`. -/
theorem face_fourSimplexEquiv (c : Colouring complex G ι) (a : Fin 6) :
    c.face (fourSimplexEquiv a).face4.face3 =
        value c.face (a.succAbove 0) (a.succAbove 1) (a.succAbove 2) ∧
      c.face (fourSimplexEquiv a).face0.face0 =
        value c.face (a.succAbove 2) (a.succAbove 3) (a.succAbove 4) := by
  have h0 : ((facet (n := 4) a).vertex 0 : Fin 6) = a.succAbove 0 := facet_vertex a 0
  have h1 : ((facet (n := 4) a).vertex 1 : Fin 6) = a.succAbove 1 := facet_vertex a 1
  have h2 : ((facet (n := 4) a).vertex 2 : Fin 6) = a.succAbove 2 := facet_vertex a 2
  have h3 : ((facet (n := 4) a).vertex 3 : Fin 6) = a.succAbove 3 := facet_vertex a 3
  have h4 : ((facet (n := 4) a).vertex 4 : Fin 6) = a.succAbove 4 := facet_vertex a 4
  constructor
  · refine (eq_value c.face _).trans ?_
    change value c.face ((facet (n := 4) a).vertex 0) ((facet (n := 4) a).vertex 1)
      ((facet (n := 4) a).vertex 2) = _
    rw [h0, h1, h2]
  · refine (eq_value c.face _).trans ?_
    change value c.face ((facet (n := 4) a).vertex 2) ((facet (n := 4) a).vertex 3)
      ((facet (n := 4) a).vertex 4) = _
    rw [h2, h3, h4]

include B in
open Classical in
/-- Over the boundary of the 5-simplex, with `P` the set of the 4-simplices of sign `1`, the
product of the crossings `b(g₀₁₂, g₂₃₄)` of the six 4-simplices, inverted on those outside
`P`, is `1` for every colouring. -/
theorem finprod_crossing (P : Set complex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : (TriangulationB.simplexBoundaryB 4).Simplex 4,
      (∀ i, s.vertex i = ξ.toFun i) ∧ (orientation 4).sign s = 1)
    (c : Colouring complex G ι) :
    ∏ᶠ ξ : complex.OrdFourSimplex,
      (if ξ ∈ P then b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0)
        else (b.toFun (c.face ξ.face4.face3) (c.face ξ.face0.face0))⁻¹) = 1 := by
  rw [← finprod_comp_equiv fourSimplexEquiv, finprod_eq_prod_of_fintype]
  have hmem : ∀ a : Fin 6, fourSimplexEquiv a ∈ P ↔ Even (a : ℕ) := by
    intro a
    refine (ordFourSimplexEquiv_mem_iff (orientation 4) P hP (facet (n := 4) a)).trans ?_
    rw [orientation_sign_facet, neg_one_pow_eq_one_iff_even (by decide)]
  simp_rw [hmem, (face_fourSimplexEquiv c _).1, (face_fourSimplexEquiv c _).2]
  rw [Fin.prod_univ_six, if_pos (by decide), if_neg (by decide), if_pos (by decide),
    if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  have h1 := value_add_value B c (w := 0) (x := 1) (y := 2) (z := 3) (by decide) (by decide)
    (by decide)
  have h2 := value_add_value B c (w := 2) (x := 3) (y := 4) (z := 5) (by decide) (by decide)
    (by decide)
  change b.toFun (value c.face 1 2 3) (value c.face 3 4 5) *
      (b.toFun (value c.face 0 2 3) (value c.face 3 4 5))⁻¹ *
      b.toFun (value c.face 0 1 3) (value c.face 3 4 5) *
      (b.toFun (value c.face 0 1 2) (value c.face 2 4 5))⁻¹ *
      b.toFun (value c.face 0 1 2) (value c.face 2 3 5) *
      (b.toFun (value c.face 0 1 2) (value c.face 2 3 4))⁻¹ = 1
  have k1 : b.toFun (value c.face 1 2 3) (value c.face 3 4 5) *
      b.toFun (value c.face 0 1 3) (value c.face 3 4 5) =
      b.toFun (value c.face 0 2 3) (value c.face 3 4 5) *
        b.toFun (value c.face 0 1 2) (value c.face 3 4 5) := by
    rw [← b.map_add_left, ← b.map_add_left, h1]
  have k2 : b.toFun (value c.face 0 1 2) (value c.face 3 4 5) *
      b.toFun (value c.face 0 1 2) (value c.face 2 3 5) =
      b.toFun (value c.face 0 1 2) (value c.face 2 4 5) *
        b.toFun (value c.face 0 1 2) (value c.face 2 3 4) := by
    rw [← b.map_add_right, ← b.map_add_right, h2]
  calc b.toFun (value c.face 1 2 3) (value c.face 3 4 5) *
        (b.toFun (value c.face 0 2 3) (value c.face 3 4 5))⁻¹ *
        b.toFun (value c.face 0 1 3) (value c.face 3 4 5) *
        (b.toFun (value c.face 0 1 2) (value c.face 2 4 5))⁻¹ *
        b.toFun (value c.face 0 1 2) (value c.face 2 3 5) *
        (b.toFun (value c.face 0 1 2) (value c.face 2 3 4))⁻¹
      = (b.toFun (value c.face 1 2 3) (value c.face 3 4 5) *
          b.toFun (value c.face 0 1 3) (value c.face 3 4 5)) *
        b.toFun (value c.face 0 1 2) (value c.face 2 3 5) *
        ((b.toFun (value c.face 0 2 3) (value c.face 3 4 5))⁻¹ *
          (b.toFun (value c.face 0 1 2) (value c.face 2 4 5))⁻¹ *
          (b.toFun (value c.face 0 1 2) (value c.face 2 3 4))⁻¹) := by ac_rfl
    _ = b.toFun (value c.face 0 2 3) (value c.face 3 4 5) *
          (b.toFun (value c.face 0 1 2) (value c.face 2 4 5) *
            b.toFun (value c.face 0 1 2) (value c.face 2 3 4)) *
        ((b.toFun (value c.face 0 2 3) (value c.face 3 4 5))⁻¹ *
          (b.toFun (value c.face 0 1 2) (value c.face 2 4 5))⁻¹ *
          (b.toFun (value c.face 0 1 2) (value c.face 2 3 4))⁻¹) := by
        rw [k1, mul_assoc (b.toFun (value c.face 0 2 3) (value c.face 3 4 5)), k2]
    _ = (b.toFun (value c.face 0 2 3) (value c.face 3 4 5) *
          (b.toFun (value c.face 0 2 3) (value c.face 3 4 5))⁻¹) *
        (b.toFun (value c.face 0 1 2) (value c.face 2 4 5) *
          (b.toFun (value c.face 0 1 2) (value c.face 2 4 5))⁻¹) *
        (b.toFun (value c.face 0 1 2) (value c.face 2 3 4) *
          (b.toFun (value c.face 0 1 2) (value c.face 2 3 4))⁻¹) := by ac_rfl
    _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]

include B in
/-- Over the boundary of the 5-simplex, oriented by the signs `(-1) ^ a`, the product of the
15j symbols of the pointed category with the twist of its quadratic form is `1` for every
colouring. -/
theorem finprod_fifteenJ (c : Colouring complex G ι) :
    ∏ᶠ ξ : complex.OrdFourSimplex,
      fifteenJ k (Pointed.quadraticTwist b) Pointed.mk B (orientation 4) c ξ = 1 := by
  have hP : ∀ ξ : complex.OrdFourSimplex,
      ξ ∈ {ξ : complex.OrdFourSimplex | ∃ s : (TriangulationB.simplexBoundaryB 4).Simplex 4,
        (∀ i, s.vertex i = ξ.toFun i) ∧ (orientation 4).sign s = 1} ↔
      ∃ s : (TriangulationB.simplexBoundaryB 4).Simplex 4,
        (∀ i, s.vertex i = ξ.toFun i) ∧ (orientation 4).sign s = 1 := fun _ => Iff.rfl
  refine (finprod_congr fun ξ => fifteenJ_eq_symbol (T := TriangulationB.simplexBoundaryB 4)
    Pointed.mk B (Pointed.isRibbon_quadraticTwist b) (orientation 4) c ξ).trans ?_
  refine (finprod_symbol_pointed B (orientation 4) _ hP c
    (Pointed.isRibbon_quadraticTwist b)).trans ?_
  simp_rw [Pointed.ribbonScalarDim_quadraticTwist, mul_one]
  have h2 := congrArg (Units.coeHom k)
    ((finprod_crossing_pointed B (orientation 4) _ hP c).symm.trans (finprod_crossing B _ hP c))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h2
  exact h2

/-- The pairs `0 < y < z` of vertices, which stand for the triangles that contain the
vertex `0`. -/
abbrev Pair : Type :=
  {p : Fin 6 × Fin 6 // 0 < p.1 ∧ p.1 < p.2}

/-- The labels of a colouring on the triangles that contain the vertex `0`. -/
def restrict (c : Colouring complex G ι) (p : Pair) : G :=
  c.face (tri 0 p.1.1 p.1.2 p.2.1 p.2.2)

include B in
/-- A colouring for the pointed category is determined by its labels on the triangles that
contain the vertex `0`. -/
theorem restrict_injective :
    Function.Injective (restrict : Colouring complex G ι → Pair → G) := by
  intro c c' h
  refine eq_of_face_eq_pointed B (funext fun σ => ?_)
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hm⟩ := σ
  by_cases hx : x = 0
  · subst hx
    exact congrFun h ⟨(y, z), hxy, hyz⟩
  · have h0x : (0 : Fin 6) < x := (Fin.pos_iff_ne_zero' x).2 hx
    have e1 := face_add_face_pointed B c (tet 0 x y z h0x hxy hyz)
    have e2 := face_add_face_pointed B c' (tet 0 x y z h0x hxy hyz)
    have a1 : c.face (tri 0 y z (h0x.trans hxy) hyz) =
        c'.face (tri 0 y z (h0x.trans hxy) hyz) := congrFun h ⟨(y, z), h0x.trans hxy, hyz⟩
    have a2 : c.face (tri 0 x z h0x (hxy.trans hyz)) =
        c'.face (tri 0 x z h0x (hxy.trans hyz)) := congrFun h ⟨(x, z), h0x, hxy.trans hyz⟩
    have a3 : c.face (tri 0 x y h0x hxy) = c'.face (tri 0 x y h0x hxy) :=
      congrFun h ⟨(x, y), h0x, hxy⟩
    change c.face ⟨(x, y, z), hxy, hyz, hm⟩ + c.face (tri 0 x z h0x (hxy.trans hyz)) =
      c.face (tri 0 y z (h0x.trans hxy) hyz) + c.face (tri 0 x y h0x hxy) at e1
    change c'.face ⟨(x, y, z), hxy, hyz, hm⟩ + c'.face (tri 0 x z h0x (hxy.trans hyz)) =
      c'.face (tri 0 y z (h0x.trans hxy) hyz) + c'.face (tri 0 x y h0x hxy) at e2
    rw [a1, a2, a3] at e1
    exact add_right_cancel (e1.trans e2.symm)

include B in
/-- Every function on the triangles that contain the vertex `0` is the restriction of a
colouring for the pointed category: the label of a triangle `x < y < z` with `0 < x` is
`g(0yz) + g(0xy) - g(0xz)`. -/
theorem restrict_surjective :
    Function.Surjective (restrict : Colouring complex G ι → Pair → G) := by
  intro φ
  classical
  let φ' : Fin 6 → Fin 6 → G := fun y z => if h : 0 < y ∧ y < z then φ ⟨(y, z), h⟩ else 0
  let f : complex.OrdTriangle → G := fun σ =>
    if σ.1.1 = 0 then φ' σ.1.2.1 σ.1.2.2
    else φ' σ.1.2.1 σ.1.2.2 + φ' σ.1.1 σ.1.2.1 - φ' σ.1.1 σ.1.2.2
  have hf : ∀ τ : complex.OrdTetrahedron, f τ.face0 + f τ.face2 = f τ.face1 + f τ.face3 := by
    rintro ⟨⟨w, x, y, z⟩, hwx, hxy, hyz, hm⟩
    have hx : x ≠ 0 := fun h => by
      subst h
      exact absurd hwx (Fin.not_lt_zero w)
    change (if x = 0 then φ' y z else φ' y z + φ' x y - φ' x z) +
        (if w = 0 then φ' x z else φ' x z + φ' w x - φ' w z) =
      (if w = 0 then φ' y z else φ' y z + φ' w y - φ' w z) +
        (if w = 0 then φ' x y else φ' x y + φ' w x - φ' w y)
    rw [if_neg hx]
    split_ifs <;> abel
  refine ⟨⟨f, fun τ => f τ.face0 + f τ.face2,
    fun τ => Classical.choice (nonempty_index_pointed B rfl),
    fun τ => Classical.choice (nonempty_index_pointed B (hf τ).symm)⟩, funext fun p => ?_⟩
  change (if (0 : Fin 6) = 0 then φ' p.1.1 p.1.2
    else φ' p.1.1 p.1.2 + φ' 0 p.1.1 - φ' 0 p.1.2) = φ p
  rw [if_pos rfl]
  exact dif_pos p.2

include B in
/-- The boundary of the 5-simplex has `|G| ^ 10` colourings for the pointed category of a
finite abelian group `G`. -/
theorem natCard_colouring [Finite G] : Nat.card (Colouring complex G ι) = Nat.card G ^ 10 := by
  rw [Nat.card_eq_of_bijective _ ⟨restrict_injective B, restrict_surjective B⟩, Nat.card_fun]
  congr 1
  rw [Nat.card_eq_fintype_card]
  decide

end Pointed

end simplexBoundaryB

end CraneYetter
