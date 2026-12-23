import Canon.Lemmas.Bicategory.GradedWords.Braiding
import Canon.Lemmas.CraneYetter.CofaceRoles
import Canon.Lemmas.CraneYetter.SimplexBoundary

/-!
# 2-cocycles on the boundary of the 5-simplex

The boundary of the 5-simplex is the complex on the vertices `0, …, 5` whose faces are the
non-empty proper sets of vertices; it triangulates the 4-sphere.  A function `g` on its 20
triangles with values in an abelian group `G` is a *2-cocycle* when
`g(012) + g(023) = g(123) + g(013)` on every tetrahedron `0 < 1 < 2 < 3`.

* Every orientation of the boundary of the 5-simplex gives the 4-simplex omitting the vertex
  `a` the sign `(-1) ^ a`, or gives each of them the sign `-(-1) ^ a`
  (`DouglasReutter.simplexBoundaryB.sign_facet`).
* A 2-cocycle is determined by its values on the ten triangles that contain the vertex `0`,
  which are arbitrary: there are `|G| ^ 10` of them
  (`DouglasReutter.simplexBoundaryB.natCard_cocycle`).
* For a bicharacter `c` and a 2-cocycle `g`, the product over the six 4-simplices of the
  values `c (g(234)) (g(012))`, inverted on the 4-simplices of sign `-1`, is `1`, whatever the
  orientation (`DouglasReutter.simplexBoundaryB.finprod_crossing`): the relations of the
  tetrahedra `0123` and `2345` make the six factors cancel.  So the sum of these products
  over the 2-cocycles is `|G| ^ 10`
  (`DouglasReutter.simplexBoundaryB.finsum_mul_finprod_crossing`).
-/

namespace DouglasReutter

namespace simplexBoundaryB

open PreAbstractSimplicialComplex GradedWords TriangulationB.simplexBoundaryB
open CraneYetter.simplexBoundaryB

section Sign

/-- Removing the vertex `a` and the `i`-th of the other vertices leaves the vertices other
than `0` and `b` in two cases only. -/
private theorem erase_erase_eq_iff : ∀ b : Fin 6, b ≠ 0 → ∀ a : Fin 6, ∀ i : Fin 5,
    ((Finset.univ.erase a).erase (a.succAbove i) = (Finset.univ.erase (0 : Fin 6)).erase b ↔
      (a = 0 ∧ i.succ = b) ∨ (a = b ∧ i = 0)) := by
  decide

/-- The relation between the coefficients of the 4-simplices omitting `0` and `b` in a cycle,
read off at the tetrahedron omitting both. -/
private theorem eq_of_sum_eq_zero (σ : Fin 6 → ℤ) : ∀ b : Fin 6, b ≠ 0 →
    (∑ a : Fin 6, ∑ i : Fin 5,
      (if (a = 0 ∧ i.succ = b) ∨ (a = b ∧ i = 0) then (-1 : ℤ) ^ (i : ℕ) * σ a else 0)) = 0 →
    σ b = (-1) ^ (b : ℕ) * σ 0 := by
  intro b hb h
  fin_cases b
  · exact absurd rfl hb
  all_goals
    simp only [Fin.sum_univ_six, Fin.sum_univ_five] at h
    simp (decide := true) at h
    simp
    omega

/-- Every orientation of the boundary of the 5-simplex gives the 4-simplex omitting the vertex
`a` the sign `(-1) ^ a` times the sign of the 4-simplex omitting the vertex `0`: the signed sum
of the 4-simplices is a cycle. -/
theorem sign_facet (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) (b : Fin 6) :
    oT.sign (facet b) = (-1) ^ (b : ℕ) * oT.sign (facet 0) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have ht : (Finset.univ.erase (0 : Fin 6)).erase b ∈
      (TriangulationB.simplexBoundaryB 4).complex.faces := by
    have hcard : ((Finset.univ.erase (0 : Fin 6)).erase b).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
    exact mem_faces (Finset.card_pos.1 (by rw [hcard]; decide)) hcard.le
  have h0 := oT.boundary_eq_zero _ ht
  rw [finsum_eq_sum_of_fintype, ← (facetEquiv 4).sum_comp] at h0
  have h1 : ∑ a : Fin 6, ∑ i : Fin 5,
      (if (a = 0 ∧ i.succ = b) ∨ (a = b ∧ i = 0) then
        (-1 : ℤ) ^ (i : ℕ) * ((oT.sign (facet a) : ℤˣ) : ℤ) else 0) = 0 := by
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    have hiff : ((facet (n := 4) a).1.erase ((facet (n := 4) a).vertex i) =
        (Finset.univ.erase 0).erase b) ↔ (a = 0 ∧ i.succ = b) ∨ (a = b ∧ i = 0) := by
      rw [← erase_erase_eq_iff b hb a i, facet_vertex]
      rfl
    simp only [facetEquiv_apply, hiff]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact eq_of_sum_eq_zero (fun a => ((oT.sign (facet a) : ℤˣ) : ℤ)) b hb h1

end Sign

section Cocycle

variable {G : Type*} [AddCommGroup G]

/-- The relation of a tetrahedron `w < x < y < z` between the values of a 2-cocycle. -/
theorem value_add_value_of_cocycle {g : complex.OrdTriangle → G}
    (hg : ∀ κ : complex.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2)
    {w x y z : Fin 6} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    value g w x y + value g w y z = value g x y z + value g w x z := by
  have h := hg (tet w x y z hwx hxy hyz)
  unfold value
  rw [dif_pos ⟨hwx, hxy⟩, dif_pos ⟨hwx.trans hxy, hyz⟩, dif_pos ⟨hxy, hyz⟩,
    dif_pos ⟨hwx, hxy.trans hyz⟩]
  exact h

/-- The values of a function on the triangles at the triangles `012` and `234` of the
4-simplex omitting the vertex `a`. -/
theorem apply_face_fourSimplexEquiv (g : complex.OrdTriangle → G) (a : Fin 6) :
    g (fourSimplexEquiv a).face4.face3 =
        value g (a.succAbove 0) (a.succAbove 1) (a.succAbove 2) ∧
      g (fourSimplexEquiv a).face0.face0 =
        value g (a.succAbove 2) (a.succAbove 3) (a.succAbove 4) := by
  have h0 : ((facet (n := 4) a).vertex 0 : Fin 6) = a.succAbove 0 := facet_vertex a 0
  have h1 : ((facet (n := 4) a).vertex 1 : Fin 6) = a.succAbove 1 := facet_vertex a 1
  have h2 : ((facet (n := 4) a).vertex 2 : Fin 6) = a.succAbove 2 := facet_vertex a 2
  have h3 : ((facet (n := 4) a).vertex 3 : Fin 6) = a.succAbove 3 := facet_vertex a 3
  have h4 : ((facet (n := 4) a).vertex 4 : Fin 6) = a.succAbove 4 := facet_vertex a 4
  constructor
  · refine (eq_value g _).trans ?_
    change value g ((facet (n := 4) a).vertex 0) ((facet (n := 4) a).vertex 1)
      ((facet (n := 4) a).vertex 2) = _
    rw [h0, h1, h2]
  · refine (eq_value g _).trans ?_
    change value g ((facet (n := 4) a).vertex 2) ((facet (n := 4) a).vertex 3)
      ((facet (n := 4) a).vertex 4) = _
    rw [h2, h3, h4]

/-- The values of a function on the triangles at the triangles that contain the vertex `0`. -/
def restrict (g : complex.OrdTriangle → G) (p : Pair) : G :=
  g (tri 0 p.1.1 p.1.2 p.2.1 p.2.2)

/-- A 2-cocycle on the boundary of the 5-simplex is determined by its values on the triangles
that contain the vertex `0`. -/
theorem restrict_injOn :
    Set.InjOn (restrict (G := G))
      {g | ∀ κ : complex.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2} := by
  intro g hg g' hg' h
  funext σ
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hm⟩ := σ
  by_cases hx : x = 0
  · subst hx
    exact congrFun h ⟨(y, z), hxy, hyz⟩
  · have h0x : (0 : Fin 6) < x := (Fin.pos_iff_ne_zero' x).2 hx
    have e1 := hg (tet 0 x y z h0x hxy hyz)
    have e2 := hg' (tet 0 x y z h0x hxy hyz)
    have a1 : g (tri 0 y z (h0x.trans hxy) hyz) = g' (tri 0 y z (h0x.trans hxy) hyz) :=
      congrFun h ⟨(y, z), h0x.trans hxy, hyz⟩
    have a2 : g (tri 0 x z h0x (hxy.trans hyz)) = g' (tri 0 x z h0x (hxy.trans hyz)) :=
      congrFun h ⟨(x, z), h0x, hxy.trans hyz⟩
    have a3 : g (tri 0 x y h0x hxy) = g' (tri 0 x y h0x hxy) := congrFun h ⟨(x, y), h0x, hxy⟩
    change g (tri 0 x y h0x hxy) + g (tri 0 y z (h0x.trans hxy) hyz) =
      g ⟨(x, y, z), hxy, hyz, hm⟩ + g (tri 0 x z h0x (hxy.trans hyz)) at e1
    change g' (tri 0 x y h0x hxy) + g' (tri 0 y z (h0x.trans hxy) hyz) =
      g' ⟨(x, y, z), hxy, hyz, hm⟩ + g' (tri 0 x z h0x (hxy.trans hyz)) at e2
    rw [a1, a2, a3] at e1
    exact add_right_cancel (e1.symm.trans e2)

/-- Every function on the triangles that contain the vertex `0` is the restriction of a
2-cocycle: the value at a triangle `x < y < z` with `0 < x` is `g(0xy) + g(0yz) - g(0xz)`. -/
theorem exists_cocycle_restrict_eq (φ : Pair → G) :
    ∃ g : complex.OrdTriangle → G,
      (∀ κ : complex.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2) ∧
        restrict g = φ := by
  classical
  let φ' : Fin 6 → Fin 6 → G := fun y z => if h : 0 < y ∧ y < z then φ ⟨(y, z), h⟩ else 0
  let g : complex.OrdTriangle → G := fun σ =>
    if σ.1.1 = 0 then φ' σ.1.2.1 σ.1.2.2
    else φ' σ.1.1 σ.1.2.1 + φ' σ.1.2.1 σ.1.2.2 - φ' σ.1.1 σ.1.2.2
  refine ⟨g, ?_, funext fun p => ?_⟩
  · rintro ⟨⟨w, x, y, z⟩, hwx, hxy, hyz, hm⟩
    have hx : x ≠ 0 := fun h => by
      subst h
      exact absurd hwx (Fin.not_lt_zero w)
    change (if w = 0 then φ' x y else φ' w x + φ' x y - φ' w y) +
        (if w = 0 then φ' y z else φ' w y + φ' y z - φ' w z) =
      (if x = 0 then φ' y z else φ' x y + φ' y z - φ' x z) +
        (if w = 0 then φ' x z else φ' w x + φ' x z - φ' w z)
    rw [if_neg hx]
    split_ifs <;> abel
  · change (if (0 : Fin 6) = 0 then φ' p.1.1 p.1.2
      else φ' 0 p.1.1 + φ' p.1.1 p.1.2 - φ' 0 p.1.2) = φ p
    rw [if_pos rfl]
    exact dif_pos p.2

/-- The boundary of the 5-simplex has `|G| ^ 10` 2-cocycles with values in a finite abelian
group `G`. -/
theorem natCard_cocycle [Finite G] :
    Nat.card {g : complex.OrdTriangle → G //
      ∀ κ : complex.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2} =
      Nat.card G ^ 10 := by
  have hbij : Function.Bijective fun g : {g : complex.OrdTriangle → G //
      ∀ κ : complex.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2} =>
      restrict g.1 :=
    ⟨fun g g' h => Subtype.ext (restrict_injOn g.2 g'.2 h), fun φ => by
      obtain ⟨g, hg, h⟩ := exists_cocycle_restrict_eq φ
      exact ⟨⟨g, hg⟩, h⟩⟩
  rw [Nat.card_eq_of_bijective _ hbij, Nat.card_fun]
  congr 1
  rw [Nat.card_eq_fintype_card]
  decide

end Cocycle

section Crossing

variable {G : Type*} [AddCommGroup G] {k : Type*} [Field k]

/-- Six non-zero scalars with `x₀ x₂ = x₁ y` and `y x₄ = x₃ x₅` have alternating product
`1`, and so have their inverses. -/
private theorem alternating_mul_eq_one {x₀ x₁ x₂ x₃ x₄ x₅ y : k} (h₀ : x₀ ≠ 0) (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0) (h₄ : x₄ ≠ 0) (h₅ : x₅ ≠ 0) (e₁ : x₀ * x₂ = x₁ * y)
    (e₂ : y * x₄ = x₃ * x₅) :
    x₀ * x₁⁻¹ * x₂ * x₃⁻¹ * x₄ * x₅⁻¹ = 1 ∧ x₀⁻¹ * x₁ * x₂⁻¹ * x₃ * x₄⁻¹ * x₅ = 1 := by
  have h : x₀ * x₂ * x₄ = x₁ * x₃ * x₅ := by
    rw [e₁, mul_assoc, e₂, mul_assoc]
  constructor
  · field_simp
    exact h
  · field_simp
    exact h.symm

open scoped Classical in
/-- Over the boundary of the 5-simplex with any orientation, for a bicharacter `c` and a
2-cocycle `g`, the product over the six 4-simplices of the values `c (g(234)) (g(012))`,
inverted on the 4-simplices of sign `-1`, is `1`. -/
theorem finprod_crossing (c : Bichar G k)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) {g : complex.OrdTriangle → G}
    (hg : ∀ κ : complex.OrdTetrahedron, g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2) :
    (∏ᶠ ξ : complex.OrdFourSimplex,
      if ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
          (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
        c (g ξ.face0.face0) (g ξ.face4.face3)
      else (c (g ξ.face0.face0) (g ξ.face4.face3))⁻¹) = 1 := by
  rw [← finprod_comp_equiv fourSimplexEquiv, finprod_eq_prod_of_fintype]
  have hmem : ∀ a : Fin 6,
      (∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
        (∀ i, t.vertex i = (fourSimplexEquiv a).toFun i) ∧ oT.sign t = 1) ↔
      oT.sign (facet a) = 1 := fun a =>
    CraneYetter.exists_vertex_eq_toFun_and_sign_iff oT (facet (n := 4) a)
  simp_rw [hmem, (apply_face_fourSimplexEquiv g _).1, (apply_face_fourSimplexEquiv g _).2]
  rw [Fin.prod_univ_six, sign_facet oT 1, sign_facet oT 2, sign_facet oT 3, sign_facet oT 4,
    sign_facet oT 5]
  have e1 := value_add_value_of_cocycle hg (w := 0) (x := 1) (y := 2) (z := 3) (by decide)
    (by decide) (by decide)
  have e2 := value_add_value_of_cocycle hg (w := 2) (x := 3) (y := 4) (z := 5) (by decide)
    (by decide) (by decide)
  have k1 : c (value g 3 4 5) (value g 1 2 3) * c (value g 3 4 5) (value g 0 1 3) =
      c (value g 3 4 5) (value g 0 2 3) * c (value g 3 4 5) (value g 0 1 2) := by
    rw [← c.map_add_right, ← c.map_add_right, ← e1, add_comm]
  have k2 : c (value g 3 4 5) (value g 0 1 2) * c (value g 2 3 5) (value g 0 1 2) =
      c (value g 2 4 5) (value g 0 1 2) * c (value g 2 3 4) (value g 0 1 2) := by
    rw [← c.map_add_left, ← c.map_add_left, ← e2, add_comm]
  obtain ⟨hpos, hneg⟩ := alternating_mul_eq_one (c.ne_zero _ _) (c.ne_zero _ _) (c.ne_zero _ _)
    (c.ne_zero _ _) (c.ne_zero _ _) (c.ne_zero _ _) k1 k2
  rcases Int.units_eq_one_or (oT.sign (facet 0)) with h | h
  · rw [h, if_pos rfl, if_neg (by decide), if_pos (by decide), if_neg (by decide),
      if_pos (by decide), if_neg (by decide)]
    exact hpos
  · rw [h, if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide),
      if_neg (by decide), if_pos (by decide)]
    exact hneg

open scoped Classical in
/-- Over the boundary of the 5-simplex with any orientation, for a bicharacter `c` of a finite
abelian group `G` and a scalar `a`, the sum over the 2-cocycles `g` of `a` times the product
over the six 4-simplices of the values `c (g(234)) (g(012))`, inverted on the 4-simplices of
sign `-1`, is `a · |G| ^ 10`. -/
theorem finsum_mul_finprod_crossing [Fintype G] (c : Bichar G k)
    (oT : (TriangulationB.simplexBoundaryB 4).Orientation 4) (a : k) :
    (∑ᶠ g : {g : (TriangulationB.simplexBoundaryB 4).complex.OrdTriangle → G //
        ∀ κ : (TriangulationB.simplexBoundaryB 4).complex.OrdTetrahedron,
          g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2},
      a * ∏ᶠ ξ : (TriangulationB.simplexBoundaryB 4).complex.OrdFourSimplex,
        if ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
            (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3)
        else (c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3))⁻¹) =
      a * (Fintype.card G : k) ^ 10 := by
  have hcross : ∀ g : {g : (TriangulationB.simplexBoundaryB 4).complex.OrdTriangle → G //
      ∀ κ : (TriangulationB.simplexBoundaryB 4).complex.OrdTetrahedron,
        g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2},
      (a * ∏ᶠ ξ : (TriangulationB.simplexBoundaryB 4).complex.OrdFourSimplex,
        if ∃ t : (TriangulationB.simplexBoundaryB 4).Simplex 4,
            (∀ i, t.vertex i = ξ.toFun i) ∧ oT.sign t = 1 then
          c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3)
        else (c (g.1 ξ.face0.face0) (g.1 ξ.face4.face3))⁻¹) = a := fun g => by
    refine (congrArg (a * ·) (Eq.trans (finprod_congr fun ξ => ?_)
      (finprod_crossing c oT g.2))).trans (mul_one a)
    exact @if_congr _ _ _ _ _ _ _ _ _ Iff.rfl rfl rfl
  have hN : Nat.card {g : (TriangulationB.simplexBoundaryB 4).complex.OrdTriangle → G //
      ∀ κ : (TriangulationB.simplexBoundaryB 4).complex.OrdTetrahedron,
        g κ.face3 + g κ.face1 = g κ.face0 + g κ.face2} = Nat.card G ^ 10 :=
    natCard_cocycle
  rw [finsum_congr hcross, CraneYetter.finsum_const_eq_card_nsmul, hN, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Nat.cast_pow, mul_comm]

end Crossing

end simplexBoundaryB

end DouglasReutter
